/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingleUnitNormalization
public import MathlibExt.Algebra.Homology.DerivedCategory.InjectiveResolutionSingleUnitNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusVerticalEdgeNaturality

/-!
# Additive coefficient naturality of the singleton unit in every degree

The original coefficient singleton unit commutes with the native derived
transformation for arbitrary additive coefficient functors. The proved
source and target chart equations identify each unit with its degree-zero
diagonal. Coefficient naturality of the shifted reader then reduces the
square to the existing degree-zero unit equation.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

universe uC vC wC uD vD wD

namespace CategoryTheory.NatTrans

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

/-- The original singleton units are natural in additive coefficient
functors in every integer degree. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleUnit_naturality_all_degrees (n : ℤ) :
    F.rightDerivedFunctorPlusSingleUnit n ≫
        whiskerLeft (DerivedCategory.Plus.singleFunctor C n)
          (whiskerRight α.rightDerivedFunctorPlus (DerivedCategory.Plus.homologyFunctor D n)) =
      α ≫ G.rightDerivedFunctorPlusSingleUnit n := by
  apply NatTrans.ext
  funext X
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app]
  let eF := (F.rightDerivedFunctorPlusSingleHomologyIsoZero n).app X
  let eG := (G.rightDerivedFunctorPlusSingleHomologyIsoZero n).app X
  have hF : (F.rightDerivedFunctorPlusSingleUnit n).app X ≫ eF.hom =
      (F.rightDerivedFunctorPlusSingleUnit 0).app X := by
    simpa only [NatTrans.comp_app, Functor.associator_inv_app,
      Category.id_comp, Category.comp_id] using
      congrArg (fun η => η.app X) (F.rightDerivedFunctorPlusSingleUnit_diagonal n)
  have hG : (G.rightDerivedFunctorPlusSingleUnit n).app X ≫ eG.hom =
      (G.rightDerivedFunctorPlusSingleUnit 0).app X := by
    simpa only [NatTrans.comp_app, Functor.associator_inv_app,
      Category.id_comp, Category.comp_id] using
      congrArg (fun η => η.app X) (G.rightDerivedFunctorPlusSingleUnit_diagonal n)
  have hn : (DerivedCategory.Plus.homologyFunctor D n).map
        (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C n).obj X)) ≫
      eG.hom = eF.hom ≫ (DerivedCategory.Plus.homologyFunctor D 0).map
        (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X)) :=
    α.rightDerivedFunctorPlusSingleHomologyIsoZero_naturality n X
  apply (cancel_mono eG.hom).1
  simp only [Category.assoc]
  rw [hn, reassoc_of% hF, hG]
  exact α.rightDerivedFunctorPlusSingleUnit_naturality X

end CategoryTheory.NatTrans
