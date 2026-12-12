/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.Square.TreeColoring
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! Tests for the closed-neighborhood bound and for the tree hypothesis in the sharp bound. -/

namespace SimpleGraph.TreeSquareTests

-- Every pair of vertices in the five-cycle is either adjacent or has a common neighbor.
private theorem pentagon_square : (cycleGraph 5).square = ⊤ := by
  ext u v
  rw [square_adj, top_adj]
  refine ⟨And.left, ?_⟩
  intro h; exact ⟨h, (by decide : ∀ x y : Fin 5, x ≠ y → (cycleGraph 5).Adj x y ∨
    ∃ z, (cycleGraph 5).Adj x z ∧ (cycleGraph 5).Adj z y) u v h⟩

-- The extra hypotheses on the upper bound matter: the square of the five-cycle takes
-- five colors though maximum degree plus one is only three.
example : (cycleGraph 5).square.chromaticNumber = 5 ∧ (cycleGraph 5).maxDegree + 1 = 3 := by
  constructor
  · simp [pentagon_square, chromaticNumber_top]
  · decide

-- An empty graph on no vertices is not a tree. The nonempty lower bound would be false.
example : (pathGraph 0).square.chromaticNumber = 0 ∧ (pathGraph 0).maxDegree + 1 = 1 := by
  exact ⟨chromaticNumber_eq_zero_of_isEmpty, by simp⟩

-- The one-vertex tree has degree zero but still needs a color.
example : (pathGraph 1).square.chromaticNumber = 1 := by
  have h : (pathGraph 1).IsTree := isTree_pathGraph_add_one 0
  rw [h.chromaticNumber_square, show (pathGraph 1).maxDegree = 0 by decide]
  rfl

-- A path of length five has cliques of size three in the square, not six.
example : (pathGraph 6).square.chromaticNumber = 3 ∧ (pathGraph 6).square.cliqueNum = 3 := by
  have h := isTree_pathGraph_add_one 5
  have d : (pathGraph 6).maxDegree = 2 := by decide
  exact ⟨by rw [h.chromaticNumber_square, d]; rfl, by rw [h.cliqueNum_square, d]⟩

-- A vertex with four leaves forces five distinct colors in the square although
-- the underlying star is bipartite.
example : (starGraph (0 : Fin 5)).square.chromaticNumber = 5 ∧
    ¬ (starGraph (0 : Fin 5)).square.Colorable 4 := by
  have h := (isTree_starGraph (0 : Fin 5)).chromaticNumber_square
  have d : (starGraph (0 : Fin 5)).maxDegree = 4 := by decide
  rw [d] at h
  refine ⟨h, fun bad => ?_⟩
  have le := bad.chromaticNumber_le
  rw [h] at le
  exact (by decide : ¬ ((5 : ℕ∞) ≤ 4)) le

-- Restore the endpoint of a path with *any* prescribed three-coloring of the other
-- vertices, not merely with a fresh choice of optimal coloring on the whole path.
example (c : ((pathGraph 4).induce ({0}ᶜ : Set (Fin 4))).square.Coloring (Fin 3)) :
    ∃ C : (pathGraph 4).square.Coloring (Fin 3), ∀ x : ({0}ᶜ : Set (Fin 4)), C x = c x :=
  c.exists_extend_square_of_leaf (p := 1) (by decide) (by decide) (by decide)

-- An edge and infinitely many isolated vertices: the local extension needs no finite host.
private abbrev oneEdge : SimpleGraph ℕ := fromRel fun x y => x = 0 ∧ y = 1
private instance : Fintype (oneEdge.neighborSet 1) :=
  Fintype.ofFinset {0} (fun n => by simp [mem_neighborSet, fromRel, eq_comm]; omega)

example (c : (oneEdge.induce {0}ᶜ).square.Coloring (Fin 2)) :
    ∃ C : oneEdge.square.Coloring (Fin 2), ∀ x : ({0}ᶜ : Set ℕ), C x = c x := by
  apply c.exists_extend_square_of_leaf (p := 1)
  · decide
  · intro w hw; exact (hw.2.resolve_right (fun h => by omega)).2
  · decide

end SimpleGraph.TreeSquareTests
