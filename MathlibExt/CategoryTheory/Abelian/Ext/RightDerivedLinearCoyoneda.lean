/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyoneda
public import MathlibExt.CategoryTheory.Abelian.RightDerivedComparison
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Second-variable linear Hom derivation and Ext

Forget the scalar structure only through the actual exact ModuleCat forgetful
functor. Its homology comparison and the native linear-Coyoneda equality give
a natural comparison with additive Coyoneda. The existing injective-resolution
Ext comparison then gives the additive map to Ext, retaining coefficient maps.
No chosen comparison isomorphism is an input.
-/

@[expose] public noncomputable section

universe r v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.DerivedCoyoneda

variable (R : Type r) [Ring R]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
variable [HasInjectiveResolutions C] [HasExt.{v} C]
variable (X : C) {Y Y' : C} (I : InjectiveResolution Y) (n : ℕ)

/-- The scalar-forgetful equality is the native linear-Coyoneda equality. -/
def linearCoyonedaForgetIso :
    (linearCoyoneda R C).obj (op X) ⋙ forget₂ (ModuleCat.{v} R) AddCommGrpCat ≅
      preadditiveCoyoneda.obj (op X) := eqToIso (by
  change ((linearCoyoneda R C ⋙
      (Functor.whiskeringRight C (ModuleCat.{v} R) AddCommGrpCat.{v}).obj
        (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj (op X)) = _
  rw [whiskering_linearCoyoneda₂])

/-- Exact scalar forgetting commutes with ordinary right derivation through the actual models. -/
def rightDerivedLinearCoyonedaForgetIso :
    ((linearCoyoneda R C).obj (op X)).rightDerived n ⋙
        forget₂ (ModuleCat.{v} R) AddCommGrpCat ≅
      (preadditiveCoyoneda.obj (op X)).rightDerived n := by
  let U : ModuleCat.{v} R ⥤ AddCommGrpCat.{v} := forget₂ _ _
  letI : Functor.PreservesHomology U := {
    preservesKernels := fun f => by infer_instance
    preservesCokernels := fun f => by infer_instance }
  exact (Functor.rightDerivedCompIso ((linearCoyoneda R C).obj (op X)) U n).symm ≪≫
    Functor.rightDerivedIsoOfNatIso (linearCoyonedaForgetIso R X) n

/-- The actual linear Hom-derived object maps additively to the injective-resolution Ext object. -/
def rightDerivedLinearCoyonedaObjAddEquiv :
    ↥((((linearCoyoneda R C).obj (op X)).rightDerived n).obj Y) ≃+
      Abelian.Ext X Y n :=
  (Iso.addCommGroupIsoToAddEquiv
    ((rightDerivedLinearCoyonedaForgetIso R X n).app Y)).trans
      (rightDerivedCoyonedaObjAddEquiv X I n)

/-- Coefficient compatibility uses the actual resolution morphism and Ext postcomposition. -/
lemma rightDerivedLinearCoyonedaObjAddEquiv_naturality
    (I' : InjectiveResolution Y') {g : Y ⟶ Y'}
    (φ : InjectiveResolution.Hom I I' g)
    (a : ↥((((linearCoyoneda R C).obj (op X)).rightDerived n).obj Y)) :
    rightDerivedLinearCoyonedaObjAddEquiv R X I' n
        ((((linearCoyoneda R C).obj (op X)).rightDerived n).map g a) =
      (rightDerivedLinearCoyonedaObjAddEquiv R X I n a).comp
        (Abelian.Ext.mk₀ g) (add_zero n) := by
  have h := ConcreteCategory.congr_hom
    ((rightDerivedLinearCoyonedaForgetIso R X n).hom.naturality g) a
  change ((rightDerivedLinearCoyonedaForgetIso R X n).hom.app Y')
      ((((linearCoyoneda R C).obj (op X)).rightDerived n).map g a) =
    ((preadditiveCoyoneda.obj (op X)).rightDerived n).map g
      ((rightDerivedLinearCoyonedaForgetIso R X n).hom.app Y a) at h
  change rightDerivedCoyonedaObjAddEquiv X I' n
      ((rightDerivedLinearCoyonedaForgetIso R X n).hom.app Y'
        ((((linearCoyoneda R C).obj (op X)).rightDerived n).map g a)) = _
  exact (congrArg (rightDerivedCoyonedaObjAddEquiv X I' n) h).trans
    (rightDerivedCoyonedaObjAddEquiv_naturality X I n I' φ
      ((rightDerivedLinearCoyonedaForgetIso R X n).hom.app Y a))

end CategoryTheory.DerivedCoyoneda
