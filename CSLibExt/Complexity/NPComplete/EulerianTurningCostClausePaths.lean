/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostClauseTrace

/-!
# The two ends of a path through a clause triangle

Cut a clause triangle at its satisfied corners. Each component of the remaining triangle has
exactly two open sides. The mate of an open side is the other open side in that component.
This uses the finite calculation on three corners, not a traversal of the whole reduction.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

/-- For an open side, find the second open side in the same triangle component. The default is
used only when the required hypotheses on the triangle and the starting side do not hold. -/
def openSideMate (opened : Fin 3 → Bool) (p : TriangleSide) : TriangleSide :=
  ((openSidesInComponent opened (triangleSideEdge p)).find? (· != p)).getD p

/-- The chosen other side is open, reachable without passing a cut, and distinct; taking its
mate returns the starting side. This calculation covers the eight cut patterns on a triangle. -/
theorem openSideMate_properties : ∀ (opened : Fin 3 → Bool),
    (List.finRange 3).any opened = true → ∀ p, opened p.1 = true →
      let q := openSideMate opened p
      opened q.1 = true ∧
        triangleReach opened (triangleSideEdge p) (triangleSideEdge q) = true ∧
        q ≠ p ∧ openSideMate opened q = p := by
  decide

/-- A continuation crosses exactly one uncut corner, in one direction or the other. -/
theorem triangleTurn_eq_true_iff : ∀ (opened : Fin 3 → Bool) (e f : Fin 3),
    triangleTurn opened e f = true ↔
      ∃ j : Fin 3, opened j = false ∧
        ((e = junctionRingPrev j ∧ f = j) ∨ (e = j ∧ f = junctionRingPrev j)) := by
  decide

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
