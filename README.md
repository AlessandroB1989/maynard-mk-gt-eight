# Une borne explicite pour la constante de Maynard

Lean 4 vérifie le théorème suivant dans la notation de PrimeGapsLib.

```lean
theorem Erdos968Product.exists_M_gt_eight : ∃ k : ℕ, 8 < PrimeGaps.M k
```

## Reproduire la vérification

Depuis la racine de ce dépôt, avec Git, Python 3, elan et un accès réseau, lancer

```sh
python3 verify.py
```

Le script récupère deux révisions Git fixées dans `verify.py`, utilise Lean 4.33.1 et le cache de Mathlib, puis compile les deux fichiers Lean. Prévoir plusieurs gigaoctets au premier lancement. En fin de vérification, Lean affiche les axiomes du théorème, `propext`, `Classical.choice` et `Quot.sound`. Pour réutiliser des installations locales aux mêmes révisions, définir `PRIME_GAPS_SRC` et `FORMAL_CONJECTURES_SRC` avec leurs chemins absolus.

## Ce que la preuve apporte à Erdős 968

Imaginez une fenêtre contenant plusieurs positions où chercher des premiers. Le crible de Maynard attribue des poids aux fenêtres. Si la moyenne pondérée du nombre de premiers dépasse deux, au moins une fenêtre en contient trois. La constante mathématique Mₖ mesure la qualité des poids que l’on peut construire à partir de k coordonnées.

Notre témoin part du profil 1/t sur l’intervalle ]1, exp(128)]. On multiplie une copie du profil pour chaque coordonnée et on limite leur somme en travaillant sur un simplexe. Le premier fichier estime la perte due à cette restriction et montre que le quotient obtenu dépasse 8. Le second compare ce quotient à la constante Mₖ définie dans PrimeGapsLib.

Pourquoi 8 ? Dans le crible de Maynard, le niveau de distribution θ fourni par Bombieri–Vinogradov peut être choisi juste en dessous de 1/2. Lorsque Mₖ dépasse strictement 8, on peut prendre θ entre 4/Mₖ et 1/2, de sorte que θ Mₖ/2 dépasse deux. Le théorème du crible permet alors d’obtenir trois premiers dans des fenêtres de largeur fixe arbitrairement éloignées. Ces groupes expliquent les deux baisses consécutives du rapport entre un premier et son rang dans la variante d’Erdős 968.

La vérification de ce dépôt s’arrête à la borne Mₖ > 8. Le passage par le crible décrit sa portée mathématique. La variante complète a déjà une preuve Lean distincte, soumise par Kay0k1. [Preuve de la variante](https://github.com/lefttosolve2/open-math-agents/pull/92915)

## Sources

Formalisation réalisée avec Codex. La constante et son interface Lean viennent de [PrimeGapsLib, Axiom Math](https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477). Le cadre mathématique est celui de James Maynard, [Small gaps between primes](https://doi.org/10.4007/annals.2015.181.1.7).
