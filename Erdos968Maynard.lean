import Erdos968Product
import PrimeGapsTheory.Variational.MkVerified

open MeasureTheory Set Finset EuclideanSpace
open scoped PrimeGaps
namespace Erdos968Product

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def coords {n : ℕ} (L : ℝ) (x : E n) : Fin n → ℝ := fun i => L * x i
noncomputable def witness {n : ℕ} (L : ℝ) (x : E n) := ∏ i, g (L*x i)
lemma witness_sq {n : ℕ} (L : ℝ) (x : E n) : witness L x ^ 2 = W (coords L x) := by
  unfold witness W coords
  exact (Finset.prod_pow ..).symm
lemma gsmall (u : ℝ) : g u ≤ 1 := by
  by_cases h : u ∈ Ioc 1 T
  · simp only [g, indicator_of_mem h]; exact inv_le_one_of_one_le₀ h.1.le
  · simp [g,h]
lemma witness_mem (n : ℕ) (L : ℝ) : MemLp (witness (n := n) L) 2 (volume.restrict (𝓡 n)) := by
  have : IsFiniteMeasure (volume.restrict (𝓡 n)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_scaledStdSimplex.measure_lt_top⟩
  apply MemLp.of_bound (C := 1)
  · apply Measurable.aestronglyMeasurable
    unfold witness
    exact Finset.measurable_prod _ (fun i _ => gm.comp (measurable_const.mul ((EuclideanSpace.proj i).continuous.measurable)))
  · apply ae_of_all; intro x
    unfold witness
    rw [Real.norm_eq_abs, abs_of_nonneg (prod_nonneg (fun i _ => gnn _))]
    exact prod_le_one (fun i _ => gnn _) (fun i _ => gsmall _)

lemma pull (n : ℕ) (L : ℝ) (hL : 0 < L) (q : (Fin n → ℝ) → ℝ) :
    (∫ x : E n, q (coords L x)) = (L^n)⁻¹ * ∫ t, q t := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  change (∫ t : Fin n → ℝ, q (L • t)) = _
  simpa using Measure.integral_comp_smul_of_nonneg (μ := volume) q L (hR := hL.le)

lemma norm_cost {n : ℕ} {L : ℝ} (hL : 0 < L) (x : E n) (pos : ∀ i, 0 ≤ x i) :
    cost (coords L x) = L * ∑ i, x i := by
  unfold cost coords
  rw [mul_sum]; exact sum_congr rfl fun i _ => max_eq_right (mul_nonneg hL.le (pos i))

lemma outside_neg {n : ℕ} {L : ℝ} (hL : 0 < L) (x : E n) (neg : ¬ ∀ i, 0 ≤ x i) :
    W (coords L x) = 0 := by
  push Not at neg
  obtain ⟨i, hi⟩ := neg
  apply prod_eq_zero (mem_univ i)
  have ht : coords L x i ∉ Ioc 1 T := by
    intro h; have hu := h.1; change 1 < L*x i at hu; linarith [mul_neg_of_pos_of_neg hL hi]
  simp [g, ht]

lemma energy_eq (n : ℕ) (L : ℝ) (hL : 0 < L) :
    ‖(witness_mem n L).toLp _‖^2 = (L^n)⁻¹ * kept n L := by
  rw [PrimeGaps.I_toLp_eq, ← integral_indicator isClosed_scaledStdSimplex.measurableSet]
  unfold kept
  rw [← pull n L hL ({t | cost t ≤ L}.indicator W)]
  apply integral_congr_ae; apply ae_of_all; intro x
  by_cases hp : ∀ i, 0 ≤ x i
  · have iff : x ∈ 𝓡 n ↔ cost (coords L x) ≤ L := by
      rw [norm_cost hL x hp, mem_scaledStdSimplex_iff]
      constructor
      · intro h; simpa using mul_le_mul_of_nonneg_left h.2 hL.le
      · intro h; exact ⟨hp, (mul_le_mul_iff_right₀ hL).mp (by simpa using h : L * ∑ i, x i ≤ L * 1)⟩
    by_cases h : x ∈ 𝓡 n <;> simp [indicator, h, iff.mp, ← iff, witness_sq]
  · have h : x ∉ 𝓡 n := fun hx => hp hx.1
    by_cases hc : cost (coords L x) ≤ L <;> simp [indicator, h, hc, outside_neg hL x hp]

lemma inner_profile (L b : ℝ) (hL : 0 < L) :
    (∫ s in Icc 0 b, g (L*s)) = L⁻¹ * slice (L*b) := by
  rw [← integral_indicator measurableSet_Icc, slice, ← integral_indicator measurableSet_Iic]
  have eqn : (fun s : ℝ => (Icc 0 b).indicator (fun t => g (L*t)) s) =
      fun s => (Iic (L*b)).indicator g (L*s) := by
    funext s
    by_cases hs : 0 ≤ s
    · simp [indicator, hs, mul_le_mul_iff_right₀ hL]
    · have h : L*s ∉ Ioc 1 T := by intro h; linarith [h.1, mul_neg_of_pos_of_neg hL (lt_of_not_ge hs)]
      simp [indicator, hs, g, h]
  rw [eqn, Measure.integral_comp_mul_left]; simp [abs_of_pos (inv_pos.mpr hL)]

lemma marginal_eq (n : ℕ) (i : Fin (n+1)) (L : ℝ) (hL : 0 < L) :
    PrimeGaps.J i ((witness_mem (n+1) L).toLp _) =
    (L^n)⁻¹ * (L⁻¹^2 * marginal n L) := by
  rw [PrimeGaps.J_toLp_eq_iterated]
  change (∫ x : E n in 𝓡 n, (∫ s in Icc 0 (1-∑ j, x j), witness L (insertLp i s x))^2) = _
  rw [← integral_indicator isClosed_scaledStdSimplex.measurableSet]
  have eqn := pull n L hL (fun t => L⁻¹^2 * (W t * slice (L-cost t)^2))
  conv at eqn => rhs; rw [integral_const_mul]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) eqn
  by_cases hx : x ∈ 𝓡 n
  · rw [indicator_of_mem hx]
    have factor (s : ℝ) : witness L (insertLp i s x) = g (L*s) * witness L x := by
      unfold witness; rw [Fin.prod_univ_succAbove _ i]
      simp [insertLp_apply_same, insertLp_apply_succAbove]
    simp_rw [factor]; rw [integral_mul_const, inner_profile _ _ hL, norm_cost hL x hx.1]
    rw [mul_sub, mul_one]; rw [mul_pow, mul_pow, witness_sq]; ring
  · rw [indicator_of_notMem hx]
    by_cases hp : ∀ j, 0 ≤ x j
    · have hs : 1 < ∑ j, x j := lt_of_not_ge (fun h => hx ⟨hp,h⟩)
      have hb : L - cost (coords L x) < 0 := by rw [norm_cost hL x hp]; nlinarith [mul_pos hL (sub_pos.mpr hs)]
      have zero : slice (L-cost (coords L x)) = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro s hs; unfold g; apply indicator_of_notMem
        intro ht; have := ht.1; change s ≤ _ at hs; linarith
      simp [zero]
    · simp [outside_neg hL x hp]

end Erdos968Product

namespace Erdos968Product

theorem ratio_le_M (n : ℕ) (L : ℝ) (hL : 0 < L) :
    productRatio (n+1) L ≤ PrimeGaps.M (n+1) := by
  let f := (witness_mem (n+1) L).toLp _
  have h := PrimeGaps.M_ge (f := f)
  have e : ‖f‖^2 = _ := energy_eq (n+1) L hL
  have j (i : Fin (n+1)) : PrimeGaps.J i f = _ := marginal_eq n i L hL
  simp_rw [j] at h
  rw [e] at h
  refine le_trans (le_of_eq ?_) h
  simp [productRatio, pow_succ, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, hL.ne']

theorem exists_M_gt_eight : ∃ k : ℕ, 8 < PrimeGaps.M k := by
  obtain ⟨m, hm⟩ := exists_nat_gt T
  let L : ℝ := 768*((m:ℝ)+2)
  have h : 8 < productRatio (m+2) L := productRatio_gt_eight m (by linarith)
  exact ⟨m+2, h.trans_le (ratio_le_M (m+1) L (by dsimp [L]; positivity))⟩

end Erdos968Product
#print axioms Erdos968Product.exists_M_gt_eight
