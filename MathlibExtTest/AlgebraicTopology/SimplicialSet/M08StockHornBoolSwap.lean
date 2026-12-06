/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.AlgebraicTopology.SimplicialSet.M08StockHornDeltaOne

/-! # The Boolean involution on the two labelled horn pushouts

On the cell leg the involution changes only the Boolean label. On the old leg it
fixes the original horn. These equations determine the square of the involution.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace M08StockHornBoolSwap

open M08StockHornDegreeOne M08StockHornDeltaOne

/-- Exchange the two labels without changing the simplex coordinate. -/
def flipLabel (X : Type) : (Bool × X) ⟶ (Bool × X) :=
  ↾fun pair => (Bool.not pair.1, pair.2)

theorem flipLabel_sq (X : Type) : flipLabel X ≫ flipLabel X = 𝟙 (Bool × X) := by
  apply ConcreteCategory.ext_apply
  rintro ⟨label, coordinate⟩
  change (Bool.not (Bool.not label), coordinate) = (label, coordinate)
  cases label <;> rfl

section Descent

variable {L D P : Type} {J : (Bool × L) ⟶ (Bool × D)} {A : (Bool × L) ⟶ L}
variable {cell : (Bool × D) ⟶ P} {old : L ⟶ P}

theorem swap_compatible (pushout : IsPushout J A cell old)
    (cellSquare : J ≫ flipLabel D = flipLabel L ≫ J)
    (oldSquare : flipLabel L ≫ A = A) : J ≫ (flipLabel D ≫ cell) = A ≫ old := by
  calc
    _ = (J ≫ flipLabel D) ≫ cell := (Category.assoc _ _ _).symm
    _ = (flipLabel L ≫ J) ≫ cell := by rw [cellSquare]
    _ = flipLabel L ≫ (A ≫ old) := by rw [Category.assoc, pushout.w]
    _ = (flipLabel L ≫ A) ≫ old := (Category.assoc _ _ _).symm
    _ = _ := by rw [oldSquare]

/-- Descend the label swap through the given pushout, fixing its old leg. -/
noncomputable def descendSwap (pushout : IsPushout J A cell old)
    (cellSquare : J ≫ flipLabel D = flipLabel L ≫ J)
    (oldSquare : flipLabel L ≫ A = A) : P ⟶ P :=
  pushout.desc (flipLabel D ≫ cell) old (swap_compatible pushout cellSquare oldSquare)

theorem descendSwap_cell (pushout : IsPushout J A cell old)
    (cellSquare : J ≫ flipLabel D = flipLabel L ≫ J)
    (oldSquare : flipLabel L ≫ A = A) :
    cell ≫ descendSwap pushout cellSquare oldSquare = flipLabel D ≫ cell :=
  pushout.inl_desc _ _ (swap_compatible pushout cellSquare oldSquare)

theorem descendSwap_old (pushout : IsPushout J A cell old)
    (cellSquare : J ≫ flipLabel D = flipLabel L ≫ J)
    (oldSquare : flipLabel L ≫ A = A) : old ≫ descendSwap pushout cellSquare oldSquare = old :=
  pushout.inr_desc _ _ (swap_compatible pushout cellSquare oldSquare)

theorem descendSwap_sq (pushout : IsPushout J A cell old)
    (cellSquare : J ≫ flipLabel D = flipLabel L ≫ J)
    (oldSquare : flipLabel L ≫ A = A) :
    descendSwap pushout cellSquare oldSquare ≫ descendSwap pushout cellSquare oldSquare = 𝟙 P := by
  let swap := descendSwap pushout cellSquare oldSquare
  change swap ≫ swap = 𝟙 P
  have cellSwap : cell ≫ swap = flipLabel D ≫ cell :=
    descendSwap_cell pushout cellSquare oldSquare
  have oldSwap : old ≫ swap = old := descendSwap_old pushout cellSquare oldSquare
  apply pushout.hom_ext
  · calc
      cell ≫ (swap ≫ swap) = (cell ≫ swap) ≫ swap := (Category.assoc _ _ _).symm
      _ = (flipLabel D ≫ cell) ≫ swap := by rw [cellSwap]
      _ = flipLabel D ≫ (flipLabel D ≫ cell) := by rw [Category.assoc, cellSwap]
      _ = (flipLabel D ≫ flipLabel D) ≫ cell := (Category.assoc _ _ _).symm
      _ = cell ≫ 𝟙 P := by rw [flipLabel_sq, Category.id_comp, Category.comp_id]
  · rw [← Category.assoc, oldSwap, oldSwap, Category.comp_id]

end Descent

abbrev cellLegOne : (Bool × TriangleEdge) ⟶ Joined :=
  Types.Pushout.inl domainToCell domainToOld

abbrev oldLegOne : HornEdge ⟶ Joined := Types.Pushout.inr domainToCell domainToOld

theorem pushoutOne : IsPushout domainToCell domainToOld cellLegOne oldLegOne :=
  IsPushout.of_isColimit (Types.Pushout.isColimitCocone domainToCell domainToOld)

theorem flipOne_cell_square :
    domainToCell ≫ flipLabel TriangleEdge = flipLabel HornEdge ≫ domainToCell := by
  apply ConcreteCategory.ext_apply
  rintro ⟨label, edge⟩
  rfl

theorem flipOne_old_square : flipLabel HornEdge ≫ domainToOld = domainToOld := by
  apply ConcreteCategory.ext_apply
  rintro ⟨label, edge⟩
  rfl

noncomputable def swapOne : Joined ⟶ Joined :=
  descendSwap pushoutOne flipOne_cell_square flipOne_old_square

theorem swapOne_cell_leg : cellLegOne ≫ swapOne = flipLabel TriangleEdge ≫ cellLegOne :=
  descendSwap_cell pushoutOne flipOne_cell_square flipOne_old_square

theorem swapOne_old_leg : oldLegOne ≫ swapOne = oldLegOne :=
  descendSwap_old pushoutOne flipOne_cell_square flipOne_old_square

theorem swapOne_sq : swapOne ≫ swapOne = 𝟙 Joined :=
  descendSwap_sq pushoutOne flipOne_cell_square flipOne_old_square

theorem swapOne_missing (label : Bool) :
    swapOne (missingEdge label) = missingEdge (Bool.not label) :=
  congrArg (fun f : (Bool × TriangleEdge) ⟶ Joined => f (label, standardFace 1)) swapOne_cell_leg

theorem flipTwo_cell_square :
    domainToCellTwo ≫ flipLabel TriangleTwo = flipLabel HornTwo ≫ domainToCellTwo := by
  apply ConcreteCategory.ext_apply
  rintro ⟨label, simplex⟩
  rfl

theorem flipTwo_old_square : flipLabel HornTwo ≫ domainToOldTwo = domainToOldTwo := by
  apply ConcreteCategory.ext_apply
  rintro ⟨label, simplex⟩
  rfl

noncomputable def swapTwo : JoinedTwo ⟶ JoinedTwo :=
  descendSwap degreeTwo_pushout flipTwo_cell_square flipTwo_old_square

theorem swapTwo_cell_leg : cellLegTwo ≫ swapTwo = flipLabel TriangleTwo ≫ cellLegTwo :=
  descendSwap_cell degreeTwo_pushout flipTwo_cell_square flipTwo_old_square

theorem swapTwo_old_leg : oldLegTwo ≫ swapTwo = oldLegTwo :=
  descendSwap_old degreeTwo_pushout flipTwo_cell_square flipTwo_old_square

theorem swapTwo_sq : swapTwo ≫ swapTwo = 𝟙 JoinedTwo :=
  descendSwap_sq degreeTwo_pushout flipTwo_cell_square flipTwo_old_square

theorem swapTwo_whole (label : Bool) :
    swapTwo (wholeTriangle label) = wholeTriangle (Bool.not label) :=
  congrArg (fun f : (Bool × TriangleTwo) ⟶ JoinedTwo => f (label, topSimplex)) swapTwo_cell_leg

end M08StockHornBoolSwap
