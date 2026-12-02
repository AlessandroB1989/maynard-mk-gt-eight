import Mathlib

open MeasureTheory Set Finset Filter
open scoped BigOperators

namespace Erdos968Product

noncomputable def T : ℝ := Real.exp 128
noncomputable def g (t : ℝ) := (Ioc 1 T).indicator (fun x : ℝ => x⁻¹) t
noncomputable def D : ℝ := 1 - T⁻¹
noncomputable def W {n : ℕ} (x : Fin n → ℝ) := ∏ i, g (x i) ^ 2
def cost {n : ℕ} (x : Fin n → ℝ) := ∑ i, max 0 (x i)
noncomputable def box (n : ℕ) := ∫ x : Fin n → ℝ, W x

theorem Tgt : 2 < T := by unfold T; linarith [Real.add_one_le_exp (128:ℝ)]
theorem gnn (t : ℝ) : 0 ≤ g t := by
  unfold g
  rw [Set.indicator_apply]
  split_ifs with h
  · exact inv_nonneg.mpr (by linarith [h.1] : 0 ≤ t)
  · rfl
@[fun_prop] theorem gm : Measurable g := measurable_inv.indicator measurableSet_Ioc
theorem g_int : Integrable g := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
  apply IntegrableOn.mono_set (ContinuousOn.integrableOn_Icc ?_) Ioc_subset_Icc_self
  exact continuousOn_inv₀.mono (fun x hx => by change x ≠ 0; linarith [hx.1])
theorem sq_int : Integrable (fun t => g t ^ 2) := by
  have h : (fun t => g t ^ 2) = (Ioc 1 T).indicator (fun x : ℝ => x⁻¹ ^ 2) := by
    funext t; unfold g; by_cases ht : t ∈ Ioc 1 T <;> simp [ht]
  rw [h]
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
  apply IntegrableOn.mono_set (ContinuousOn.integrableOn_Icc ?_) Ioc_subset_Icc_self
  exact (continuousOn_inv₀.mono (fun x hx => by change x ≠ 0; linarith [hx.1])).pow 2

theorem weighted_id (t : ℝ) : max 0 t * g t ^ 2 = g t := by
  unfold g; by_cases h : t ∈ Ioc 1 T
  · have hp : 0 < t := by linarith [h.1]
    simp [h, max_eq_right hp.le, pow_two, hp.ne']
  · simp [h]

theorem integral_g : (∫ t, g t) = 128 := by
  unfold g
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith [Tgt])]
  simp [T]
theorem integral_sq : (∫ t, g t ^ 2) = D := by
  have h : (fun t => g t ^ 2) = (Ioc 1 T).indicator (fun x : ℝ => x ^ (-2:ℤ)) := by
    funext t; unfold g; by_cases ht : t ∈ Ioc 1 T <;> simp [ht, zpow_neg, inv_pow]
  rw [h, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith [Tgt])]
  have z := integral_zpow (a := (1:ℝ)) (b := T) (n := (-2:ℤ))
    (Or.inr ⟨by norm_num, Set.notMem_uIcc_of_lt (by norm_num) (by linarith [Tgt])⟩)
  rw [z]; unfold D; norm_num; ring
theorem W_int (n : ℕ) : Integrable (W (n := n)) := Integrable.fintype_prod fun _ => sq_int
theorem Wnn {n : ℕ} (x : Fin n → ℝ) : 0 ≤ W x := prod_nonneg fun _ _ => sq_nonneg _
theorem box_exact (n : ℕ) : box n = D ^ n := by
  unfold box W
  rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ => g t ^ 2), Fintype.card_fin, integral_sq]

-- Integrating one marked coordinate replaces its squared profile by g.
noncomputable def marked {n : ℕ} (j i : Fin n) (t : ℝ) : ℝ := if i = j then g t else g t ^ 2

theorem marked_eq {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    max 0 (x j) * W x = ∏ i, marked j i (x i) := by
  rw [W, ← mul_prod_erase _ _ (mem_univ j), ← mul_assoc, weighted_id,
      ← mul_prod_erase _ (fun i => marked j i (x i)) (mem_univ j)]
  simp only [marked]
  congr 1
  apply prod_congr rfl
  intro i hi
  simp [(mem_erase.mp hi).1]

theorem cost_integral (n : ℕ) :
    Integrable (fun x : Fin n → ℝ => cost x * W x) ∧
    (∫ x : Fin n → ℝ, cost x * W x) = n * 128 * D ^ (n-1) := by
  classical
  have eqn : (fun x : Fin n → ℝ => cost x * W x) =
      fun x => ∑ j, ∏ i, marked j i (x i) := by
    funext x; simp only [cost, sum_mul, marked_eq]
  have integr (j : Fin n) : Integrable (fun x : Fin n → ℝ => ∏ i, marked j i (x i)) := by
    apply Integrable.fintype_prod
    intro i; change Integrable (fun t => marked j i t)
    by_cases h : i = j
    · simpa only [marked, if_pos h] using g_int
    · simpa only [marked, if_neg h] using sq_int
  rw [eqn]; refine ⟨integrable_finsetSum _ (fun j _ => integr j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => integr j)]
  have item (j : Fin n) : (∫ x : Fin n → ℝ, ∏ i, marked j i (x i)) = 128 * D ^ (n-1) := by
    rw [integral_fintype_prod_volume_eq_prod, ← mul_prod_erase _ _ (mem_univ j)]
    simp only [marked, ite_true, integral_g, eq_self]
    congr 1
    calc
      _ = ∏ i ∈ univ.erase j, D := by
        apply prod_congr rfl
        intro i hi; simp [(mem_erase.mp hi).1, integral_sq]
      _ = _ := by simp
  simp_rw [item]; simp; ring


theorem cost_m (n : ℕ) : Measurable (cost (n := n)) := by unfold cost; fun_prop

noncomputable def kept (n : ℕ) (C : ℝ) :=
  ∫ x : Fin n → ℝ, {x | cost x ≤ C}.indicator W x

theorem kept_bounds (n : ℕ) (C : ℝ) (_hC : 0 < C) :
    kept n C ≤ D^n ∧ C * D^n ≤ n * 128 * D^(n-1) + C * kept n C := by
  let f : (Fin n → ℝ) → ℝ := {x | cost x ≤ C}.indicator W
  have hf : Integrable f := (W_int n).indicator (measurableSet_le (cost_m n) measurable_const)
  have small (x : Fin n → ℝ) : f x ≤ W x := by
    by_cases h : cost x ≤ C <;> simp [f, h, Wnn]
  have big (x : Fin n → ℝ) : C * W x ≤ cost x * W x + C * f x := by
    have nonneg : 0 ≤ cost x := sum_nonneg fun i _ => le_max_left _ _
    by_cases h : cost x ≤ C
    · simp [f, h, mul_nonneg nonneg (Wnn x)]
    · simpa [f, Set.indicator, h] using mul_le_mul_of_nonneg_right (le_of_not_ge h) (Wnn x)
  have eqW : (∫ x : Fin n → ℝ, W x) = D^n := box_exact n
  constructor
  · rw [← eqW]; exact integral_mono hf (W_int n) small
  · have bound := integral_mono ((W_int n).const_mul C)
        ((cost_integral n).1.add (hf.const_mul C)) big
    simp only [Pi.add_apply] at bound
    simpa only [integral_add (cost_integral n).1 (hf.const_mul C), integral_const_mul,
      (cost_integral n).2, eqW, f, kept] using bound

noncomputable def slice (b : ℝ) := ∫ t in Iic b, g t
theorem slice_mono : Monotone slice := by
  intro a b hab
  exact setIntegral_mono_set g_int.integrableOn (ae_of_all _ gnn) (ae_of_all _ (Iic_subset_Iic.mpr hab))
theorem slice_nn (b : ℝ) : 0 ≤ slice b := integral_nonneg gnn
theorem slice_full {b : ℝ} (hb : T ≤ b) : slice b = 128 := by
  rw [slice, setIntegral_eq_integral_of_forall_compl_eq_zero, integral_g]
  intro x hx; unfold g; apply indicator_of_notMem
  intro h; exact hx (h.2.trans hb)
theorem slice_le (b : ℝ) : slice b ≤ 128 :=
  (slice_mono (le_max_left b T)).trans_eq (slice_full (le_max_right b T))

-- Quadratic mass and a squared marginal, in units before division by L.
-- By symmetry every coordinate has this same marginal integral.
noncomputable def marginal (n : ℕ) (L : ℝ) :=
  ∫ x : Fin n → ℝ, W x * slice (L - cost x)^2

theorem marginal_lower (n : ℕ) (L C : ℝ) (room : C + T ≤ L) :
    128^2 * kept n C ≤ marginal n L := by
  let f : (Fin n → ℝ) → ℝ := fun x => W x * slice (L - cost x)^2
  have wm : Measurable (W (n := n)) := by unfold W; fun_prop (disch := exact gm)
  have fm : Measurable f := wm.mul ((slice_mono.measurable.comp (measurable_const.sub (cost_m n))).pow_const 2)
  have fi : Integrable f := ((W_int n).const_mul (128^2)).mono' fm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Wnn x) (sq_nonneg _))]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (slice_nn _) (slice_le _) 2) (Wnn x)).trans_eq (mul_comm _ _))
  have ind := (W_int n).indicator (measurableSet_le (cost_m n) (measurable_const (a := C)))
  rw [kept, ← integral_const_mul]
  apply integral_mono (ind.const_mul _) fi
  intro x
  change 128^2 * ({a : Fin n → ℝ | cost a ≤ C}.indicator W x) ≤ W x * slice (L - cost x)^2
  by_cases h : cost x ≤ C
  · rw [indicator_of_mem (show x ∈ {y | cost y ≤ C} from h), slice_full (by linarith)]
    exact (mul_comm _ _).le
  · rw [indicator_of_notMem (show x ∉ {y | cost y ≤ C} from h), mul_zero]; exact mul_nonneg (Wnn x) (sq_nonneg _)

end Erdos968Product

namespace Erdos968Product
theorem D_range : 1/2 < D ∧ D < 1 := by
  have h : T⁻¹ < 1/2 := by rw [← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) Tgt
  have hp : 0 < T⁻¹ := inv_pos.mpr (by linarith [Tgt])
  unfold D; constructor <;> linarith

theorem kept_half (m : ℕ) (C : ℝ) (scale : 512*((m:ℝ)+1) ≤ C) :
    D^(m+1) / 2 ≤ kept (m+1) C := by
  have hC : 0 < C := lt_of_lt_of_le (by positivity) scale
  have h := (kept_bounds (m+1) C hC).2
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ] at h ⊢
  have d : 0 < D := by linarith [D_range.1]
  have v : ((m:ℝ)+1)*128 ≤ C*D/2 := by nlinarith [mul_pos hC (sub_pos.mpr D_range.1)]
  apply le_of_mul_le_mul_left (a := C) _ hC
  nlinarith only [h, mul_le_mul_of_nonneg_right v (pow_nonneg d.le m)]

-- One factor 1/L comes from changing variables in the extra marginal integration.
noncomputable def productRatio (k : ℕ) (L : ℝ) :=
  (k : ℝ) * marginal (k-1) L / (L * kept k L)

theorem productRatio_gt_eight (m : ℕ) (wide : T ≤ (m:ℝ)+2) :
    8 < productRatio (m+2) (768*((m:ℝ)+2)) := by
  let K := (m:ℝ)+2
  have kpos : 0 < K := by dsimp [K]; positivity
  have d : 0 < D := by linarith [D_range.1]
  have half := kept_half m (767*K) (by dsimp [K]; linarith [Nat.cast_nonneg (α := ℝ) m])
  have lower := marginal_lower (m+1) (768*K) (767*K) (by change T ≤ K at wide; linarith)
  have num : (8192:ℝ) * D^(m+1) ≤ marginal (m+1) (768*K) := by linarith
  have upper := (kept_bounds (m+2) (768*K) (by positivity)).1
  have denpos : 0 < kept (m+2) (768*K) := by
    apply lt_of_lt_of_le _ (kept_half (m+1) _ ?_)
    · positivity
    · dsimp [K]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  change 8 < ((m+2:ℕ):ℝ) * marginal (m+2-1) (768*K) / (768*K * kept (m+2) (768*K))
  rw [lt_div_iff₀ (mul_pos (by positivity) denpos)]
  have hcast : ((m+2:ℕ):ℝ) = K := by dsimp [K]; push_cast; rfl
  rw [hcast, show m+2-1=m+1 by omega]
  have powle : D^(m+2) ≤ D^(m+1) := by
    rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) D_range.2.le
  have core : 8 * (768 * kept (m+2) (768*K)) < marginal (m+1) (768*K) := by
    linarith [upper.trans powle, pow_pos d (m+1)]
  nlinarith only [mul_lt_mul_of_pos_left core kpos]

theorem exists_productRatio_gt_eight : ∃ k : ℕ, 8 < productRatio k (768*k) := by
  obtain ⟨m, hm⟩ := exists_nat_gt T
  refine ⟨m+2, ?_⟩
  push_cast
  exact productRatio_gt_eight m (by linarith)

end Erdos968Product
