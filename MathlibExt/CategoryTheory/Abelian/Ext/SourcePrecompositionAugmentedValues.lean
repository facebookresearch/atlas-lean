/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.AugmentedInjectiveResolutionValues
public import MathlibExt.CategoryTheory.Abelian.RightDerived.AugmentedResolutionPrecomposition

/-!
# Source precomposition of augmented Ext values

An injective-preserving additive functor maps the supplied resolution and its
coaugmentation. The canonical right-derived precomposition map then computes
the native Ext value of the transported cohomology class in the target category.
Actual resolution lifts give covariance over the mapped source-object morphism.
The source and target categories have independent object and morphism universes.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.DerivedCoyoneda

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasInjectiveResolutions D] [HasExt.{vD} D]
variable (J : C ⥤ D) [J.Additive] [J.PreservesInjectiveObjects] [J.PreservesHomology]
variable (X : D) {P : C ⥤ AddCommGrpCat.{vD}} [P.Additive]

/-- The actual augmented comparison followed by right-derived precomposition
has the Ext value computed from the same mapped injective resolution. -/
theorem augmentedInjectiveResolutionExtValue_precomposition
    (α : P ≅ J ⋙ preadditiveCoyoneda.obj (Opposite.op X))
    {Y : C} (I : InjectiveResolution Y) (n : ℕ)
    (z : ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homology n) :
    rightDerivedCoyonedaObjAddEquiv X (J.mapInjectiveResolution I) n
      ((Functor.rightDerivedPrecompIsoOfIso J
        (preadditiveCoyoneda.obj (Opposite.op X)) α n).hom.app Y
        (P.augmentedResolutionToRightDerivedHom I.cocomplex I.ι n z)) =
    augmentedInjectiveResolutionExtValue X (J.mapInjectiveResolution I) n
      ((Functor.rightDerivedPrecompHomologyIsoOfIso J
        (preadditiveCoyoneda.obj (Opposite.op X)) α n I).hom z) := by
  let B := preadditiveCoyoneda.obj (Opposite.op X)
  let R := J.mapInjectiveResolution I
  let e := Functor.rightDerivedPrecompHomologyIsoOfIso J B α n I
  have h : P.augmentedResolutionToRightDerivedHom I.cocomplex I.ι n ≫
      (Functor.rightDerivedPrecompIsoOfIso J B α n).hom.app Y =
      e.hom ≫ B.augmentedResolutionToRightDerivedHom R.cocomplex R.ι n := by
    change P.augmentedResolutionToRightDerivedHom I.cocomplex I.ι n ≫
        (Functor.rightDerivedPrecompIsoOfIso J B α n).hom.app Y =
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex α.hom (ComplexShape.up ℕ)).app I.cocomplex) n ≫
      HomologicalComplex.homologyMap
        ((Functor.mapHomologicalComplexCompIso (F := J) (G := B)
          (Iso.refl (J ⋙ B)) (ComplexShape.up ℕ)).inv.app I.cocomplex) n ≫
      B.augmentedResolutionToRightDerivedHom
        ((J.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)
        ((HomologicalComplex.singleMapHomologicalComplex J (ComplexShape.up ℕ) 0).inv.app Y ≫
          (J.mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι) n
    exact J.augmentedResolutionToRightDerivedHom_precomposition B α I.cocomplex I.ι n
  have hz := ConcreteCategory.congr_hom h z
  change (Functor.rightDerivedPrecompIsoOfIso J B α n).hom.app Y
      (P.augmentedResolutionToRightDerivedHom I.cocomplex I.ι n z) =
    B.augmentedResolutionToRightDerivedHom R.cocomplex R.ι n (e.hom z) at hz
  change rightDerivedCoyonedaObjAddEquiv X R n
      ((Functor.rightDerivedPrecompIsoOfIso J B α n).hom.app Y
        (P.augmentedResolutionToRightDerivedHom I.cocomplex I.ι n z)) =
    rightDerivedCoyonedaObjAddEquiv X R n
      (B.augmentedResolutionToRightDerivedHom R.cocomplex R.ι n (e.hom z))
  exact congrArg (rightDerivedCoyonedaObjAddEquiv X R n) hz

/-- Pulling back the actual homology class of a target-resolution cocycle along
the earned precomposition isomorphism computes that cocycle's native Ext class. -/
theorem augmentedInjectiveResolutionExtValue_precomposition_cocycle
    (α : P ≅ J ⋙ preadditiveCoyoneda.obj (Opposite.op X))
    {Y : C} (I : InjectiveResolution Y) (n : ℕ)
    (f : X ⟶ (J.mapInjectiveResolution I).cocomplex.X n)
    (hf : f ≫ (J.mapInjectiveResolution I).cocomplex.d n (n + 1) = 0) :
    let R := J.mapInjectiveResolution I
    let e := Functor.rightDerivedPrecompHomologyIsoOfIso J
      (preadditiveCoyoneda.obj (Opposite.op X)) α n I
    let hE := homologyDataExt X R n
    let c : hE.K := ⟨f, hf⟩
    let z := ((mappedCocomplex X R).sc n).homologyπ (hE.cyclesIso.inv c)
    rightDerivedCoyonedaObjAddEquiv X R n
      ((Functor.rightDerivedPrecompIsoOfIso J
        (preadditiveCoyoneda.obj (Opposite.op X)) α n).hom.app Y
        (P.augmentedResolutionToRightDerivedHom I.cocomplex I.ι n (e.inv z))) =
      R.extMk f (n + 1) rfl hf := by
  let R := J.mapInjectiveResolution I
  let e := Functor.rightDerivedPrecompHomologyIsoOfIso J
    (preadditiveCoyoneda.obj (Opposite.op X)) α n I
  let hE := homologyDataExt X R n
  let c : hE.K := ⟨f, hf⟩
  let z := ((mappedCocomplex X R).sc n).homologyπ (hE.cyclesIso.inv c)
  change rightDerivedCoyonedaObjAddEquiv X R n
      ((Functor.rightDerivedPrecompIsoOfIso J
        (preadditiveCoyoneda.obj (Opposite.op X)) α n).hom.app Y
        (P.augmentedResolutionToRightDerivedHom I.cocomplex I.ι n (e.inv z))) =
    R.extMk f (n + 1) rfl hf
  rw [augmentedInjectiveResolutionExtValue_precomposition J X α I n]
  have he := ConcreteCategory.congr_hom e.inv_hom_id z
  change e.hom (e.inv z) = z at he
  rw [he]
  exact augmentedInjectiveResolutionExtValue_cocycle X R n f hf

/-- A source resolution lift over `g` computes postcomposition by the actual
mapped morphism `J.map g` in native Ext of the target category. -/
theorem augmentedInjectiveResolutionExtValue_precomposition_naturality
    (α : P ≅ J ⋙ preadditiveCoyoneda.obj (Opposite.op X))
    {Y Y' : C} (I : InjectiveResolution Y) (I' : InjectiveResolution Y') (n : ℕ)
    {g : Y ⟶ Y'} (φ : InjectiveResolution.Hom I I' g)
    (z : ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homology n) :
    rightDerivedCoyonedaObjAddEquiv X (J.mapInjectiveResolution I') n
      ((Functor.rightDerivedPrecompIsoOfIso J
        (preadditiveCoyoneda.obj (Opposite.op X)) α n).hom.app Y'
        (P.augmentedResolutionToRightDerivedHom I'.cocomplex I'.ι n
          (HomologicalComplex.homologyMap
            ((P.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) n z))) =
    (rightDerivedCoyonedaObjAddEquiv X (J.mapInjectiveResolution I) n
      ((Functor.rightDerivedPrecompIsoOfIso J
        (preadditiveCoyoneda.obj (Opposite.op X)) α n).hom.app Y
        (P.augmentedResolutionToRightDerivedHom I.cocomplex I.ι n z))).comp
      (Abelian.Ext.mk₀ (J.map g)) (add_zero n) := by
  let B := preadditiveCoyoneda.obj (Opposite.op X)
  let R := J.mapInjectiveResolution I
  let R' := J.mapInjectiveResolution I'
  let e := Functor.rightDerivedPrecompHomologyIsoOfIso J B α n I
  let e' := Functor.rightDerivedPrecompHomologyIsoOfIso J B α n I'
  let ψ := J.mapInjectiveResolutionHom φ
  have h := Functor.rightDerivedPrecompHomologyIsoOfIso_naturality J B α n φ
  have hz := ConcreteCategory.congr_hom h z
  change e'.hom
      (HomologicalComplex.homologyMap
        ((P.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) n z) =
    HomologicalComplex.homologyMap
      ((B.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ.hom) n (e.hom z) at hz
  rw [augmentedInjectiveResolutionExtValue_precomposition J X α I' n,
    augmentedInjectiveResolutionExtValue_precomposition J X α I n]
  change augmentedInjectiveResolutionExtValue X R' n
      (e'.hom (HomologicalComplex.homologyMap
        ((P.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) n z)) =
    (augmentedInjectiveResolutionExtValue X R n (e.hom z)).comp
      (Abelian.Ext.mk₀ (J.map g)) (add_zero n)
  rw [hz]
  exact augmentedInjectiveResolutionExtValue_naturality X R R' n ψ (e.hom z)

end CategoryTheory.DerivedCoyoneda
