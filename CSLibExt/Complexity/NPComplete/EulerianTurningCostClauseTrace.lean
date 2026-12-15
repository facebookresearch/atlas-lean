/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRing
public import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi

/-!
# Cutting a clause triangle at its satisfied corners

The three clause edges continue through an unsatisfied corner, but at a satisfied corner each
of its half-edges instead leads to an apex spoke. If at least one corner is satisfied, every
component of the remaining triangle is a path with exactly two open sides. The calculation
below checks the eight possible Boolean patterns, derived here from the triangle argument.

## References

[Ellis-Monaghan et al., *DNA origami and the complexity of Eulerian circuits with turning costs*
(§3.3, proof of Theorem 1, p. 6)][ellisMonaghan2013turningCosts].
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

/-- A corner and the side of the incident clause edge, numbered incoming then outgoing. -/
abbrev TriangleSide := Fin 3 × Fin 2

/-- Which edge of the directed cyclic triangle meets the indicated side. -/
def triangleSideEdge (p : TriangleSide) : Fin 3 :=
  if p.2 = 0 then junctionRingPrev p.1 else p.1

/-- Two triangle edges continue through their shared corner only when that corner is closed. -/
def triangleTurn (opened : Fin 3 → Bool) (e f : Fin 3) : Bool :=
  (e != f) && (List.finRange 3).any (fun i =>
    !(opened i) && decide (s(e, f) = s(junctionRingPrev i, i)))

theorem triangleTurn_comm : ∀ (opened : Fin 3 → Bool) (e f : Fin 3),
    triangleTurn opened e f = triangleTurn opened f e := by decide

theorem triangleTurn_self : ∀ (opened : Fin 3 → Bool) (e : Fin 3),
    triangleTurn opened e e = false := by decide

/-- The graph with a vertex for each clause edge and a continuation exactly at closed corners. -/
def triangleContinuation (opened : Fin 3 → Bool) : SimpleGraph (Fin 3) where
  Adj e f := triangleTurn opened e f = true
  symm := ⟨fun _ _ h => (triangleTurn_comm opened _ _).symm.trans h⟩
  loopless := ⟨fun e h => by rw [triangleTurn_self opened e] at h; cases h⟩

/-- Test the existence of a path between clause edges, allowing length at most two. -/
def triangleReach (opened : Fin 3 → Bool) (e f : Fin 3) : Bool :=
  ((e == f) || triangleTurn opened e f) || (List.finRange 3).any (fun m =>
    triangleTurn opened e m && triangleTurn opened m f)

private theorem triangleReach_trans : ∀ (opened : Fin 3 → Bool) (e f g : Fin 3),
    triangleReach opened e f = true → triangleReach opened f g = true →
      triangleReach opened e g = true := by decide

/-- The length-two test is exact for connectivity in a triangle cut at any set of corners. -/
theorem triangleReach_iff (opened : Fin 3 → Bool) (e f : Fin 3) :
    triangleReach opened e f = true ↔ (triangleContinuation opened).Reachable e f := by
  constructor
  · intro h
    simp only [triangleReach, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
      Bool.and_eq_true] at h
    rcases h with (rfl | hadj) | ⟨m, -, hem, hmf⟩
    · exact ⟨.nil⟩
    · exact (show (triangleContinuation opened).Adj e f from hadj).reachable
    · exact (show (triangleContinuation opened).Adj e m from hem).reachable.trans
        (show (triangleContinuation opened).Adj m f from hmf).reachable
  · rintro ⟨p⟩
    induction p with
    | nil => simp [triangleReach]
    | @cons e m f h _ ih =>
      have hem : triangleReach opened e m = true := by
        change triangleTurn opened e m = true at h
        simp [triangleReach, h]
      exact triangleReach_trans opened e m f hem ih

/-- List the open sides in the component of a given clause edge. -/
def openSidesInComponent (opened : Fin 3 → Bool) (e : Fin 3) : List TriangleSide :=
  ((List.finRange 3).product (List.finRange 2)).filter fun p =>
    opened p.1 && triangleReach opened e (triangleSideEdge p)

/-- If any corner is open, each component has two open sides, even if all three corners are
open and each component consists of just one clause edge. -/
theorem openSidesInComponent_length : ∀ (opened : Fin 3 → Bool),
    (List.finRange 3).any opened = true → ∀ e, (openSidesInComponent opened e).length = 2 := by
  decide

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
