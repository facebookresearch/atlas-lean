/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
public import MathlibExt.AlgebraicTopology.SimplicialSet.ModelCategory.FreeBoundaryCoefficient

/-!
# The horn and degree-two boundary in the stock simplicial corner

The coefficient retains its supplied model and its original `J`. The explicitly supplied
fibration comparison transports a left-class certificate, not a generator label. Both projections
and the diagonal are checked in the stock point-set corner of the same carrier arrow.
-/

@[expose] public section

noncomputable section

universe w u

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty SSet
open scoped Simplicial
open HomotopicalAlgebra.SSetBoundaryCoefficient

namespace HomotopicalAlgebra.SSetBoundaryCoefficient.Client

/-- The literal original Kan horn used by the test. -/
abbrev testHorn := (SSet.horn.{u} 1 (0 : Fin 2)).ι

/-- The actual chosen pushout-product with the literal degree-two boundary. -/
abbrev testCylinder := coefficientBoundaryCylinder testHorn.{u} 2

variable [ModelCategory SSet.{u}] {κ : Cardinal.{w}}
  [Fact κ.IsRegular] [OrderBot κ.ord.ToType] (d : CofibrantGenerationData SSet.{u} κ)
  (hFib : fibrations SSet.{u} = stockKanFibrations)

include hFib in
/-- The stock horn test transfers to the supplied original `J` only at the left class. -/
theorem testCylinder_originalLeft : d.J.rlp.llp testCylinder.{u}.ι := by
  let j : SSet.modelCategoryQuillen.J.toSet :=
    ⟨Arrow.mk testHorn, SSet.modelCategoryQuillen.horn_ι_mem_J 1 (0 : Fin 2)⟩
  rw [originalJRlp_eq_stock d hFib]
  exact coefficientBoundary_left j 2 rfl

section Square

variable {X Y : SSet.{u}} (p : X ⟶ Y) (hp : fibrations SSet.{u} p)
  {top : testCylinder.{u}.pt ⟶ X}
  {bottom : ((Δ[1] : SSet.{u}) ⊗ (Δ[2] : SSet.{u})) ⟶ Y}
  (sq : CommSq top testCylinder.{u}.ι p bottom)

omit [ModelCategory SSet.{u}] in
/-- The literal corner has the specified precomposition and postcomposition projections. -/
theorem testCorner_legs :
    let C := coefficientCorner testHorn p
    C.π ≫ C.fst = (MonoidalClosed.pre testHorn).app X ∧
      C.π ≫ C.snd = (ihom (Δ[1] : SSet.{u})).map p :=
  coefficientCorner_legs testHorn p

include sq

/-- The very same base square is presented to the stock parametrized adjunction. -/
def testTranspose : Arrow.mk (SSet.boundary.{u} 2).ι ⟶ Arrow.mk (coefficientCorner testHorn p).π :=
  (internalHomAdjunction₂ (C := SSet.{u})).arrowHomEquiv testCylinder
    (coefficientCorner testHorn p) (Arrow.homMk' top bottom sq.w)

/-- The old left class lifts against the actual supplied base fibration. -/
def testDiagonal : sq.LiftStruct := by
  letI : HasLiftingProperty testCylinder.{u}.ι p :=
    testCylinder_originalLeft d hFib p (d.J_rlp.symm ▸ hp)
  letI : sq.HasLift := HasLiftingProperty.sq_hasLift sq
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- The filler is the transpose of the checked carrier diagonal. -/
def testTransposeLift : Arrow.LiftStruct (testTranspose p sq) :=
  let l := testDiagonal d hFib p hp sq
  (internalHomAdjunction₂ (C := SSet.{u})).liftStructEquiv testCylinder
    (coefficientCorner testHorn p) (Arrow.homMk' top bottom sq.w)
      ⟨l.l, l.fac_left, l.fac_right⟩

/-- Check both filled projections and recover exactly the original diagonal by uncurrying. -/
theorem testTranspose_readback :
    let C := coefficientCorner testHorn p
    let l := testTransposeLift d hFib p hp sq
    (l.l ≫ C.π) ≫ C.fst = curry (testCylinder.inr ≫ top) ∧
      (l.l ≫ C.π) ≫ C.snd = curry bottom ∧ uncurry l.l = (testDiagonal d hFib p hp sq).l := by
  let adj := internalHomAdjunction₂ (C := SSet.{u})
  let C := coefficientCorner testHorn p
  let s : Arrow.mk testCylinder.{u}.ι ⟶ Arrow.mk p := Arrow.homMk' top bottom sq.w
  let l := testTransposeLift d hFib p hp sq
  exact ⟨(congrArg (fun m => m ≫ C.fst) l.fac_right).trans
      (adj.arrowHomEquiv_apply_right_fst testCylinder C s),
    (congrArg (fun m => m ≫ C.snd) l.fac_right).trans
      (adj.arrowHomEquiv_apply_right_snd testCylinder C s), uncurry_curry _⟩

end Square

end HomotopicalAlgebra.SSetBoundaryCoefficient.Client
