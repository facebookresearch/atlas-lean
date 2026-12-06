/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.AlgebraicTopology.SimplicialSet.M08StockHornFaceEquivariance

/-! # Restrictions of the three face maps to fixed points

Each face of a fixed two-simplex is fixed in degree one. On the original old horn
legs the restricted map is the horn's own face operator.
-/

@[expose] public section

open CategoryTheory
open M08StockHornDegreeOne M08StockHornDeltaOne M08StockHornIncludedFaces
open M08StockHornBoolSwap M08StockHornFaceEquivariance

namespace M08StockHornFixedFaces

abbrev FixedTwo := {x : JoinedTwo // swapTwo x = x}
abbrev FixedOne := {x : Joined // swapOne x = x}

def oldFixedTwo (z : HornTwo) : FixedTwo :=
  ⟨oldLegTwo z, congrArg (fun f : HornTwo ⟶ JoinedTwo => f z) swapTwo_old_leg⟩

def oldFixedOne (z : HornEdge) : FixedOne :=
  ⟨oldEdge z, congrArg (fun f : HornEdge ⟶ Joined => f z) swapOne_old_leg⟩

inductive FaceIndex where
  | zero | one | two

abbrev cofaceIndex : FaceIndex → Fin 3
  | .zero => 0
  | .one => 1
  | .two => 2

noncomputable abbrev faceMap : FaceIndex → (JoinedTwo ⟶ Joined)
  | .zero => deltaZero
  | .one => deltaOne
  | .two => deltaTwo

abbrev hornFace (i : FaceIndex) : HornTwo ⟶ HornEdge :=
  Horn.map (SimplexCategory.δ (cofaceIndex i)).op

/-- The unique restriction of a named face map, with its value on the original horn leg. -/
theorem fixedFace_restriction (i : FaceIndex) :
    ∃! restrict : FixedTwo → FixedOne,
      (∀ x, (restrict x).val = faceMap i x.val) ∧
      (∀ z, restrict (oldFixedTwo z) = oldFixedOne (hornFace i z)) := by
  have equivariant : swapTwo ≫ faceMap i = faceMap i ≫ swapOne := by
    cases i
    · exact deltaZero_equivariant
    · exact deltaOne_equivariant
    · exact deltaTwo_equivariant
  have onOld (z : HornTwo) : faceMap i (oldLegTwo z) = oldEdge (hornFace i z) := by
    cases i
    · exact congrArg (fun f : HornTwo ⟶ Joined => f z)
        (deltaIncluded_old_leg ⟨0, by decide⟩)
    · exact deltaOne_old z
    · exact congrArg (fun f : HornTwo ⟶ Joined => f z)
        (deltaIncluded_old_leg ⟨2, by decide⟩)
  let restrict : FixedTwo → FixedOne := fun x =>
    ⟨faceMap i x.val, by
      have atX : faceMap i (swapTwo x.val) = swapOne (faceMap i x.val) :=
        congrArg (fun f : JoinedTwo ⟶ Joined => f x.val) equivariant
      exact atX.symm.trans (congrArg (fun y : JoinedTwo => faceMap i y) x.property)⟩
  refine ⟨restrict, ⟨fun _ => rfl, ?_⟩, ?_⟩
  · intro z
    exact Subtype.ext (onOld z)
  · intro other hOther
    funext x
    exact Subtype.ext (hOther.1 x)

end M08StockHornFixedFaces
