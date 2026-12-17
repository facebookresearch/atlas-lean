/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.PlantedCliqueSeedNeighborhood

import Mathlib.Tactic.NormNum

/-!
# Concentration of the common neighborhood of a planted seed

In `G(n, 1/2, S)` with `|S| < n`, the common neighborhood of a seed `T ⊆ S` is
`|S| - |T|` plus a sum of `n - |S|` independent indicators of mean `2⁻|T|`;
Hoeffding's inequality gives the upper tail above the mean and the crude
`|S| + 2n / 2^|T|` bound, and the edges not touching `T` are independent of the
neighborhood, so the graph induced on it is a fresh planted-clique instance.
This assembles `PlantedCliqueSeedNeighborhood` for the wiki page.

Source: Noga Alon, Michael Krivelevich and Benny Sudakov, *Finding a large
hidden clique in a random graph*, Random Structures & Algorithms 13(3–4) (1998).
-/

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

namespace SimpleGraph

/-- **Concentration of the common neighborhood of a planted seed.** Let $n$ be a natural number and
$S \subseteq \{0, \ldots, n-1\}$ with $|S| < n$. Let $G(n, 1/2, S)$ be the planted-clique random
graph on the vertex set $\{0, \ldots, n-1\}$: each pair of distinct vertices is joined independently
with probability $1/2$, and then every pair of distinct vertices of $S$ is joined; for a vertex set
$U$ and $A \subseteq U$, $G(U, 1/2, A)$ is the same model on $U$ with planted set $A$. In $G(n, 1/2,
S)$, let $T \subseteq S$ and let $N(T)$ be the common neighborhood of $T$ (vertices outside $T$
adjacent to all of $T$). Then almost surely $S \setminus T \subseteq N(T)$ and $|N(T)| = |S| - |T| +
\sum_{v \notin S} Z_v$, where $Z_v$ is the indicator that $v \in N(T)$; these $n - |S|$ indicators
are independent, each of mean $2^{-|T|}$. For every $\varepsilon \ge 0$, $\Pr\bigl[|N(T)| \ge |S| -
|T| + (n - |S|)/2^{|T|} + \varepsilon\bigr] \le \exp\bigl(-2\varepsilon^2/(n - |S|)\bigr)$, and
$|N(T)| < |S| + 2n/2^{|T|}$ except with probability at most $\exp(-2n/4^{|T|})$. Moreover $N(T)$ is
independent of the graph induced on the vertices outside $T$, and for every set $U$ of vertices
outside $T$ with $\Pr[N(T) = U] > 0$, we have $S \setminus T \subseteq U$ and, conditionally on
$N(T) = U$, the graph induced on $U$ is distributed as $G(U, 1/2, S \setminus T)$.



Source: Noga Alon, Michael Krivelevich and Benny Sudakov, *Finding a large hidden clique
in a random graph*, Random Structures & Algorithms 13(3–4) (1998). -/
public theorem plantedSeedCommonNeighborhood_concentration (n : ℕ)
    (S T : Finset (Fin n)) (hS : S.card < n) (hTS : T ⊆ S) :
    (∀ᵐ G ∂((plantedCliqueModel n).conditionalLaw S).toMeasure,
      S \ T ⊆ plantedCliqueModel_seedNeighborhood T G ∧
      ((plantedCliqueModel_seedNeighborhood T G).card : ℝ) =
        ((S.card - T.card : ℕ) : ℝ) +
          ∑ v : ↥(Sᶜ : Finset (Fin n)),
            plantedCliqueModel_seedNeighborhoodIndicator T v G) ∧
    (Sᶜ : Finset (Fin n)).card = n - S.card ∧
    iIndepFun
      (fun v : ↥(Sᶜ : Finset (Fin n)) ↦
        plantedCliqueModel_seedNeighborhoodIndicator T v)
      (((plantedCliqueModel n).conditionalLaw S).toMeasure) ∧
    (∀ (v : Fin n) (hv : v ∉ S),
      ∫ G, plantedCliqueModel_seedNeighborhoodIndicator T v G
        ∂((plantedCliqueModel n).conditionalLaw S).toMeasure =
        1 / (2 : ℝ) ^ T.card) ∧
    (∀ ε : ℝ, 0 ≤ ε →
      ((plantedCliqueModel n).conditionalLaw S).toMeasure.real
        {G | ((S.card - T.card : ℕ) : ℝ) +
          ((n - S.card : ℕ) : ℝ) / (2 : ℝ) ^ T.card + ε ≤
          (plantedCliqueModel_seedNeighborhood T G).card} ≤
        Real.exp (-2 * ε ^ 2 / ((n - S.card : ℕ) : ℝ))) ∧
    (((plantedCliqueModel n).conditionalLaw S).toMeasure.real
      {G | (S.card : ℝ) + 2 * (n : ℝ) / (2 : ℝ) ^ T.card ≤
        (plantedCliqueModel_seedNeighborhood T G).card} ≤
      Real.exp (-2 * (n : ℝ) / 4 ^ T.card)) ∧
    IndepFun (plantedCliqueModel_seedNeighborhood T)
      (fun G ↦ G.induce ((Tᶜ : Finset (Fin n)) : Set (Fin n)))
      (((plantedCliqueModel n).conditionalLaw S).toMeasure) ∧
    (∀ (U : Finset (Fin n)) (hUT : Disjoint U T)
      (E : Set (SimpleGraph (U : Set (Fin n)))),
      let μ := ((plantedCliqueModel n).conditionalLaw S).toMeasure
      let A : Set (U : Set (Fin n)) := {u | (u : Fin n) ∈ S}
      μ {G | plantedCliqueModel_seedNeighborhood T G = U ∧
        G.induce (U : Set (Fin n)) ∈ E} =
        μ {G | plantedCliqueModel_seedNeighborhood T G = U} *
          ((binomialRandom (U : Set (Fin n)) ⟨1 / 2, by norm_num, by norm_num⟩).map
            (fun H ↦ H ⊔ (⊤ : SimpleGraph A).spanningCoe)) E) ∧
    (∀ (U : Finset (Fin n)),
      ((plantedCliqueModel n).conditionalLaw S).toMeasure
        {G | plantedCliqueModel_seedNeighborhood T G = U} ≠ 0 → S \ T ⊆ U) := by
  refine ⟨plantedCliqueModel_seedNeighborhood_decomposition hTS, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [Finset.card_compl, Fintype.card_fin]
  · exact plantedCliqueModel_seedNeighborhood_iIndepFun hTS
  · exact fun v hv ↦ plantedCliqueModel_seedNeighborhood_indicator_mean hTS v hv
  · exact fun ε hε ↦ plantedCliqueModel_seedNeighborhood_tail hTS hS hε
  · exact plantedCliqueModel_seedNeighborhood_large_tail hTS hS
  · exact plantedCliqueModel_seedNeighborhood_indep_induce hTS
      (Finset.disjoint_left.mpr fun _ ha ↦ Finset.mem_compl.mp ha)
  · exact fun U hUT E ↦ plantedCliqueModel_seedNeighborhood_induce_factor hTS hUT E
  · exact fun U hU ↦ plantedCliqueModel_seedNeighborhood_subset_of_ne_zero hTS hU

end SimpleGraph
