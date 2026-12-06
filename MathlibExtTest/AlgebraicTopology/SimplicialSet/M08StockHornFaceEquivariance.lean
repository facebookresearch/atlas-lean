/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.AlgebraicTopology.SimplicialSet.M08StockHornBoolSwap
public import MathlibExtTest.AlgebraicTopology.SimplicialSet.M08StockHornIncludedFaces

/-! # The three faces commute with the Boolean involutions

The cell legs take the face of the same simplex and flip only its label. The old
legs apply the horn's own face operators and are fixed by the involutions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace M08StockHornFaceEquivariance

open M08StockHornDegreeOne M08StockHornDeltaOne M08StockHornIncludedFaces M08StockHornBoolSwap

private theorem swap_cell_two (label : Bool) (z : TriangleTwo) :
    swapTwo (cellLegTwo (label, z)) = cellLegTwo (Bool.not label, z) :=
  congrArg (fun f : (Bool × TriangleTwo) ⟶ JoinedTwo => f (label, z)) swapTwo_cell_leg

private theorem swap_cell_one (label : Bool) (z : TriangleEdge) :
    swapOne (cellEdge label z) = cellEdge (Bool.not label) z :=
  congrArg (fun f : (Bool × TriangleEdge) ⟶ Joined => f (label, z)) swapOne_cell_leg

private theorem swap_old_two (z : HornTwo) : swapTwo (oldLegTwo z) = oldLegTwo z :=
  congrArg (fun f : HornTwo ⟶ JoinedTwo => f z) swapTwo_old_leg

private theorem swap_old_one (z : HornEdge) : swapOne (oldEdge z) = oldEdge z :=
  congrArg (fun f : HornEdge ⟶ Joined => f z) swapOne_old_leg

/-- The two orders of face and swap agree on each original degree-two injection. -/
abbrev CommutesOnLegs (face : JoinedTwo ⟶ Joined) : Prop :=
  (cellLegTwo ≫ (swapTwo ≫ face) = cellLegTwo ≫ (face ≫ swapOne)) ∧
    (oldLegTwo ≫ (swapTwo ≫ face) = oldLegTwo ≫ (face ≫ swapOne))

private theorem commutes_on_legs (face : JoinedTwo ⟶ Joined)
    (cellFace : TriangleTwo ⟶ TriangleEdge) (hornFace : HornTwo ⟶ HornEdge)
    (cellAt : ∀ (label : Bool) (z : TriangleTwo),
      face (cellLegTwo (label, z)) = cellEdge label (cellFace z))
    (oldAt : ∀ z : HornTwo, face (oldLegTwo z) = oldEdge (hornFace z)) :
    CommutesOnLegs face := by
  constructor
  · apply ConcreteCategory.ext_apply
    rintro ⟨label, z⟩
    change face (swapTwo (cellLegTwo (label, z))) =
      swapOne (face (cellLegTwo (label, z)))
    calc
      _ = face (cellLegTwo (Bool.not label, z)) :=
        congrArg (fun x : JoinedTwo => face x) (swap_cell_two label z)
      _ = cellEdge (Bool.not label) (cellFace z) := cellAt (Bool.not label) z
      _ = swapOne (cellEdge label (cellFace z)) := (swap_cell_one label (cellFace z)).symm
      _ = _ := congrArg (fun x : Joined => swapOne x) (cellAt label z).symm
  · apply ConcreteCategory.ext_apply
    intro z
    change face (swapTwo (oldLegTwo z)) = swapOne (face (oldLegTwo z))
    calc
      _ = face (oldLegTwo z) := congrArg (fun x : JoinedTwo => face x) (swap_old_two z)
      _ = oldEdge (hornFace z) := oldAt z
      _ = swapOne (oldEdge (hornFace z)) := (swap_old_one (hornFace z)).symm
      _ = _ := congrArg (fun x : Joined => swapOne x) (oldAt z).symm

private theorem included_commutes_on_legs (i : Included) : CommutesOnLegs (deltaIncluded i) :=
  commutes_on_legs (deltaIncluded i) (Triangle.map (faceOperator i)) (oldHornFace i)
    (fun label z =>
      congrArg (fun f : (Bool × TriangleTwo) ⟶ Joined => f (label, z))
        (deltaIncluded_cell_leg i))
    (fun z => congrArg (fun f : HornTwo ⟶ Joined => f z) (deltaIncluded_old_leg i))

theorem deltaZero_commutes_on_legs : CommutesOnLegs deltaZero :=
  included_commutes_on_legs ⟨0, by decide⟩

theorem deltaOne_commutes_on_legs : CommutesOnLegs deltaOne :=
  commutes_on_legs deltaOne (Triangle.map faceOp) (Horn.map faceOp) deltaOne_cell deltaOne_old

theorem deltaTwo_commutes_on_legs : CommutesOnLegs deltaTwo :=
  included_commutes_on_legs ⟨2, by decide⟩

theorem deltaZero_equivariant : swapTwo ≫ deltaZero = deltaZero ≫ swapOne :=
  degreeTwo_pushout.hom_ext deltaZero_commutes_on_legs.1 deltaZero_commutes_on_legs.2

theorem deltaOne_equivariant : swapTwo ≫ deltaOne = deltaOne ≫ swapOne :=
  degreeTwo_pushout.hom_ext deltaOne_commutes_on_legs.1 deltaOne_commutes_on_legs.2

theorem deltaTwo_equivariant : swapTwo ≫ deltaTwo = deltaTwo ≫ swapOne :=
  degreeTwo_pushout.hom_ext deltaTwo_commutes_on_legs.1 deltaTwo_commutes_on_legs.2

/-- The middle face after swapping the marked triangle has the opposite missing-edge label. -/
theorem deltaOne_swapped_triangle (label : Bool) :
    deltaOne (swapTwo (wholeTriangle label)) = missingEdge (Bool.not label) := by
  calc
    _ = deltaOne (wholeTriangle (Bool.not label)) :=
      congrArg (fun x : JoinedTwo => deltaOne x) (swapTwo_whole label)
    _ = _ := deltaOne_whole (Bool.not label)

end M08StockHornFaceEquivariance
