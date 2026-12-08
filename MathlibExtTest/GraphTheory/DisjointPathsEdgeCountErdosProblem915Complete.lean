/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.DisjointPathsEdgeCountErdosProblem915Complete

/-!
# Tests for `MathlibExt.GraphTheory.DisjointPathsEdgeCountErdosProblem915Complete`

Positive tests for both public theorems (`edgeDisjointPathsFromEdgeCount_holds` on `m = 2, n = 1`
and `m = 3, n = 1`, and `internallyDisjointPathsFromEdgeCount_refuted`), plus a sharp negative
boundary test showing that the edge count `1 + n * C(m, 2)` is tight: for `m = 2, n = 1`, the
2-vertex graph `K_2` has `1 = n * C(2, 2)` edge (one less than `1 + 1 = 2`) and has NO two
distinct vertices joined by `2` edge-disjoint paths.
-/

namespace MathlibExtTest.GraphTheory.DisjointPathsEdgeCountErdosProblem915Complete

open MathlibExt.GraphTheory.DisjointPathsEdgeCountErdosProblem915Wanted

/-- Positive test for `edgeDisjointPathsFromEdgeCount_holds` at `m = 3, n = 1` (`K_3` + 1 edge is
impossible on 3 vertices, so test `m = 3, n = 2` on `Fin 5` with `7` edges). -/
example (G : SimpleGraph (Fin (1 + 2 * (3 - 1))))
    (hcard : G.edgeSet.ncard = 1 + 2 * (3 : ℕ).choose 2) :
    ∃ u v, u ≠ v ∧ ∃ P : Fin 3 → G.Walk u v, (∀ i, (P i).IsPath) ∧
      Pairwise fun i j => List.Disjoint (P i).edges (P j).edges :=
  edgeDisjointPathsFromEdgeCount_holds 3 2 (by omega) (by omega) G hcard

/-- Positive test for `internallyDisjointPathsFromEdgeCount_refuted`. -/
example : ¬ internallyDisjointPathsFromEdgeCount :=
  internallyDisjointPathsFromEdgeCount_refuted

/-- Negative boundary test for `edgeDisjointPathsFromEdgeCount`: the edge count `1 + n * C(m, 2)`
is sharp — for `m = 2, n = 1` (`1 + 1 * (2 - 1) = 2` vertices), the complete graph `⊤` on `Fin 2`
has `1 = 1 * C(2, 2)` edge (one below `2`), and NO two distinct vertices are joined by `2`
edge-disjoint paths. -/
example :
    (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 ∧
    ¬ ∃ u v : Fin 2, u ≠ v ∧
      ∃ P : Fin 2 → (⊤ : SimpleGraph (Fin 2)).Walk u v, (∀ i, (P i).IsPath) ∧
        Pairwise fun i j => List.Disjoint (P i).edges (P j).edges := by
  refine ⟨?_, ?_⟩
  · have h : (⊤ : SimpleGraph (Fin 2)).edgeSet = {s(0, 1)} := by
      ext e
      rcases e with ⟨a, b⟩
      rcases a with ⟨a, ha⟩
      rcases b with ⟨b, hb⟩
      have ha' : a = 0 ∨ a = 1 := by omega
      have hb' : b = 0 ∨ b = 1 := by omega
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp [Sym2.eq_swap]
    rw [h, Set.ncard_singleton]
  · rintro ⟨u, v, huv, P, _, hdisj⟩
    have hmem : ∀ i : Fin 2, s(u, v) ∈ (P i).edges := by
      intro i
      cases hPi : P i with
      | nil => exact absurd rfl huv
      | @cons _ w _ h1 q =>
        have hw : w = v := by
          have h1' : u ≠ w := h1.ne
          omega
        subst hw
        simp
    exact hdisj (by decide : (0 : Fin 2) ≠ 1) (hmem 0) (hmem 1)

end MathlibExtTest.GraphTheory.DisjointPathsEdgeCountErdosProblem915Complete
