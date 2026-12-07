/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.PlantedClique
public import MathlibExt.Probability.HoeffdingBounded

/-!
# Concentration of the common neighborhood of a planted seed
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MathlibExt.GraphTheory.PlantedSeedCommonNeighborhoodWanted

open Classical in
/-- Vertices outside the seed that are adjacent to every seed vertex. -/
noncomputable def seedCommonNeighborhood {n : ℕ} (G : SimpleGraph (Fin n))
    (T : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v => v ∉ T ∧ ∀ t ∈ T, G.Adj v t

open Classical in
/-- **Concentration of the common neighborhood of a planted seed.** Fix `T ⊆ S` with
`|S| < n`, and draw `G` from `G(n, 1/2, S)`. The seed is fixed before sampling and may be empty.
Every vertex of `S \ T` belongs to `N(T)`, and
`|N(T)| = |S| - |T| + ∑ Zᵥ`, where the `n - |S|` outside-vertex survival indicators are
independent and have mean `2⁻|T|`. For every `ε ≥ 0`, the upper tail above the mean plus `ε`
is at most `exp (-2 ε² / (n - |S|))`. In particular,
`|N(T)| < |S| + 2n / 2^|T|` except with probability at most `exp (-2n / 4^|T|)`.

All edges not touching `T`, represented by the induced graph on its complement, are independent
of the entire set `N(T)`. Conditional on `N(T) = U`, the induced graph on `U` is a fresh planted
instance with planted set `S \ T`. The final joint-mass identity expresses this conditional law
under every relabeling `Fin U.card ≃ U`, including zero-probability neighborhoods without division.
The count identity is asserted on the support of the conditional law. Cardinalities in the
concentration bounds are cast to `ℝ` before subtraction and division.

The concentration bound specializes
`MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_ge_le` to survival indicators.
Source: Noga Alon, Michael Krivelevich and Benny Sudakov, *Finding a large hidden clique in a
random graph*, Random Structures & Algorithms 13(3–4) (1998). -/
public theorem_wanted plantedSeedCommonNeighborhood_concentration (n : ℕ)
    (S T : Finset (Fin n)) (hS : S.card < n) (hTS : T ⊆ S) :
    let law := (SimpleGraph.plantedCliqueModel n).conditionalLaw S
    let μ := law.toMeasure
    let N := fun G => seedCommonNeighborhood G T
    let Z := fun (v : {v : Fin n // v ∉ S}) (G : SimpleGraph (Fin n)) =>
      if v.val ∈ N G then (1 : ℝ) else 0
    (∀ G ∈ law.support, S \ T ⊆ N G ∧
      ((N G).card : ℝ) = (S.card : ℝ) - T.card + ∑ v, Z v G) ∧
    iIndepFun Z μ ∧
    (∀ v, μ[Z v] = 1 / (2 : ℝ) ^ T.card) ∧
    (∀ ε : ℝ, 0 ≤ ε →
      μ.real {G | (S.card : ℝ) - T.card +
        ((n : ℝ) - S.card) / (2 : ℝ) ^ T.card + ε ≤ (N G).card} ≤
        Real.exp (-2 * ε ^ 2 / ((n : ℝ) - S.card))) ∧
    (μ.real {G | (S.card : ℝ) + 2 * n / (2 : ℝ) ^ T.card ≤ (N G).card} ≤
      Real.exp (-2 * n / (4 : ℝ) ^ T.card)) ∧
    IndepFun (fun G => G.induce (T : Set (Fin n))ᶜ) N μ ∧
    (∀ (U : Finset (Fin n)) (e : Fin U.card ≃ U) (H : SimpleGraph (Fin U.card)),
      (law.map (fun G => (N G, (G.induce (U : Set (Fin n))).comap e))) (U, H) =
        (law.map N) U *
          ((SimpleGraph.plantedCliqueModel U.card).conditionalLaw
            (Finset.univ.filter fun i => (e i).val ∈ S \ T)) H)

end MathlibExt.GraphTheory.PlantedSeedCommonNeighborhoodWanted
