/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingleUnitTargetChart
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingleUnitDiagonal

/-!
# The original raw unit and the target coefficient chart

The actual bounded-homotopy unit diagonal and the original target-chart
comparison compose to give one unconditional all-degree unit factor.
The original source chart has not been cancelled: its separate shift
equation is still needed for full coefficient-unit normalization.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

universe uC vC uD vD wC wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
variable (F : C ⥤ D) [F.Additive]

/-- The same raw derived unit followed by the original target coefficient
chart is the native source diagonal followed by the degree-zero raw unit
and degree-zero target chart. No source-chart equality is assumed. -/
theorem rightDerivedFunctorPlusUnith_targetChart_diagonal (n : ℤ) (X : C) :
    let q : ∀ a : ℤ, DerivedCategory.Plus.singleFunctor C a ≅
        HomotopyCategory.Plus.singleFunctor C a ⋙ DerivedCategory.Plus.Qh :=
      fun a => Functor.fullyFaithfulCancelRight DerivedCategory.Plus.ι
        (DerivedCategory.singleFunctorIsoCompQh C a)
    let S := HomotopyCategory.Plus.singleFunctors C
    let P := F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
    let R := DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus
    let H := DerivedCategory.Plus.homologyFunctor D 0
    (H.shift n).map (F.rightDerivedFunctorPlusUnith.app ((S.functor n).obj X)) ≫
        (H.shift n).map (F.rightDerivedFunctorPlus.map ((q n).inv.app X)) ≫
        (F.rightDerivedFunctorPlusSingleHomologyIsoZero n).hom.app X =
      (H.shift n).map (((S.postcomp P).shiftIso (-n) n 0 (neg_add_cancel n)).inv.app X) ≫
        (H.shiftIso (-n) n 0 (neg_add_cancel n)).hom.app (((S.postcomp P).functor 0).obj X) ≫
        (H.shift 0).map (F.rightDerivedFunctorPlusUnith.app ((S.functor 0).obj X)) ≫
        (H.shift 0).map (F.rightDerivedFunctorPlus.map ((q 0).inv.app X)) := by
  dsimp only
  let H := DerivedCategory.Plus.homologyFunctor D 0
  let S := HomotopyCategory.Plus.singleFunctors C
  let q : ∀ a : ℤ, DerivedCategory.Plus.singleFunctor C a ≅
      HomotopyCategory.Plus.singleFunctor C a ⋙ DerivedCategory.Plus.Qh :=
    fun a => Functor.fullyFaithfulCancelRight DerivedCategory.Plus.ι
      (DerivedCategory.singleFunctorIsoCompQh C a)
  let a := (H.shift n).map (F.rightDerivedFunctorPlusUnith.app ((S.functor n).obj X))
  let b := (H.shift 0).map (F.rightDerivedFunctorPlus.map ((q 0).inv.app X))
  have hTarget := congrArg (fun f => a ≫ f)
    (F.rightDerivedFunctorPlusSingleUnitTargetChart_diagonal n X)
  have hUnit := congrArg (fun f => f ≫ b)
    (F.rightDerivedFunctorPlusUnith_single_diagonal n X)
  simpa only [Category.assoc] using hTarget.trans (by
    simpa only [Category.assoc] using hUnit)

end CategoryTheory.Functor
