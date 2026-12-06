/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CriticalGraphBipartiteDistanceErdosProblem744CriticalBipartiteDistanceTendsToInfinityRefuted

/-!
# Large critical counterexamples to the bipartite-distance conjecture

The refutation yields a chromatic number at least seven and a positive deletion budget for
which counterexamples exist beyond every prescribed order, with at least 100 vertices.

Source: T. F. Bloom, Erdős Problems, Problem #744, https://www.erdosproblems.com/744.
-/

namespace MathlibExtTest.GraphTheory
namespace
  CriticalGraphBipartiteDistanceErdosProblem744CriticalBipartiteDistanceTendsToInfinityRefuted

open MathlibExt.GraphTheory.CriticalGraphBipartiteDistanceErdosProblem744Wanted

example : ∃ k : ℕ, 7 ≤ k ∧ ∃ M : ℕ, 0 < M ∧ ∀ N : ℕ,
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), N ≤ n ∧ 100 ≤ n ∧ IsCritical G k ∧
      ∃ c : Fin n → Bool, monochromaticPairs G c < 2 * M := by
  classical
  have h : ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ M : ℕ,
      ∃ᶠ n : ℕ in Filter.atTop, ∃ G : SimpleGraph (Fin n), IsCritical G k ∧
        ∃ c : Fin n → Bool, monochromaticPairs G c < 2 * M := by
    simpa only [criticalBipartiteDistanceTendsToInfinity, not_exists, not_forall, not_imp,
      Filter.not_eventually, not_le, exists_prop] using
      criticalBipartiteDistanceTendsToInfinity_refuted
  obtain ⟨k, hk, M, hM⟩ := h 7
  obtain ⟨n, _, G, _, c, hc⟩ := hM.forall_exists_of_atTop 100
  have hpos : 0 < M := by omega
  refine ⟨k, hk, M, hpos, ?_⟩
  intro N
  obtain ⟨n, hn, G, hG, c, hc⟩ := hM.forall_exists_of_atTop (max N 100)
  exact ⟨n, G, le_trans (le_max_left _ _) hn, le_trans (le_max_right _ _) hn, hG, c, hc⟩

end CriticalGraphBipartiteDistanceErdosProblem744CriticalBipartiteDistanceTendsToInfinityRefuted
end MathlibExtTest.GraphTheory
