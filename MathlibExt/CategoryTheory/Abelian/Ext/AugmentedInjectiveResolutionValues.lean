/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyoneda
public import MathlibExt.CategoryTheory.Abelian.RightDerived.AugmentedResolutionNaturality
public import Mathlib.Algebra.Category.Grp.Abelian

/-!
# Augmented comparison values in native Ext

A cohomology class of Hom into an actual injective resolution is first sent
through the canonical augmented comparison, then through the native Ext calculation.
For a represented cocycle this value is its native `extMk` class. Actual maps
between resolutions carry these values to postcomposition by the original map.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.DerivedCoyoneda

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasInjectiveResolutions C] [HasExt.{v} C]

/-- The actual augmented comparison followed by the native supplied-resolution
Ext calculation, evaluated on the given cohomology class. -/
def augmentedInjectiveResolutionExtValue (X : C) {Y : C} (I : InjectiveResolution Y)
    (n : ℕ)
    (z : (((preadditiveCoyoneda.obj (Opposite.op X)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I.cocomplex).homology n) : Abelian.Ext X Y n :=
  rightDerivedCoyonedaObjAddEquiv X I n
    ((preadditiveCoyoneda.obj (Opposite.op X)).augmentedResolutionToRightDerivedHom
      I.cocomplex I.ι n z)

private theorem augmentedComparison_eq_native_inv (X : C) {Y : C}
    (I : InjectiveResolution Y) (n : ℕ) :
    (preadditiveCoyoneda.obj (Opposite.op X)).augmentedResolutionToRightDerivedHom
      I.cocomplex I.ι n =
    (I.isoRightDerivedObj (preadditiveCoyoneda.obj (Opposite.op X)) n).inv := by
  let F := preadditiveCoyoneda.obj (Opposite.op X)
  have h := F.augmentedResolutionToRightDerivedHom_eq_of_injectiveTarget
    I.cocomplex I.ι I (𝟙 I.cocomplex) (by simp only [Category.comp_id]) n
  simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id,
    Category.id_comp] using h

/-- The computed value uses the native homology presentation of this same
supplied resolution; no computation isomorphism is an input. -/
theorem augmentedInjectiveResolutionExtValue_eq_homologyData (X : C) {Y : C}
    (I : InjectiveResolution Y) (n : ℕ)
    (z : (((preadditiveCoyoneda.obj (Opposite.op X)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I.cocomplex).homology n) :
    augmentedInjectiveResolutionExtValue X I n z =
      (homologyDataExt X I n).homologyIso.hom z := by
  let F := preadditiveCoyoneda.obj (Opposite.op X)
  let e := I.isoRightDerivedObj F n
  have hz := ConcreteCategory.congr_hom e.inv_hom_id z
  change e.hom (e.inv z) = z at hz
  change (homologyDataExt X I n).homologyIso.hom
    (e.hom (F.augmentedResolutionToRightDerivedHom I.cocomplex I.ι n z)) = _
  rw [augmentedComparison_eq_native_inv X I n]
  exact congrArg ((homologyDataExt X I n).homologyIso.hom) hz

/-- Addition of actual cohomology classes gives addition of their native Ext values. -/
theorem augmentedInjectiveResolutionExtValue_add (X : C) {Y : C}
    (I : InjectiveResolution Y) (n : ℕ)
    (z w : (((preadditiveCoyoneda.obj (Opposite.op X)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I.cocomplex).homology n) :
    augmentedInjectiveResolutionExtValue X I n (z + w) =
      augmentedInjectiveResolutionExtValue X I n z +
        augmentedInjectiveResolutionExtValue X I n w := by
  simp only [augmentedInjectiveResolutionExtValue_eq_homologyData]
  exact (homologyDataExt X I n).homologyIso.hom.hom.map_add z w

/-- A genuine cocycle in the supplied injective resolution computes its native
Ext representative through the augmented comparison. -/
theorem augmentedInjectiveResolutionExtValue_cocycle (X : C) {Y : C}
    (I : InjectiveResolution Y) (n : ℕ) (f : X ⟶ I.cocomplex.X n)
    (hf : f ≫ I.cocomplex.d n (n + 1) = 0) :
    let hE := homologyDataExt X I n
    let c : hE.K := ⟨f, hf⟩
    augmentedInjectiveResolutionExtValue X I n
      (((mappedCocomplex X I).sc n).homologyπ (hE.cyclesIso.inv c)) =
        I.extMk f (n + 1) rfl hf := by
  let hE := homologyDataExt X I n
  let c : hE.K := ⟨f, hf⟩
  let z := ((mappedCocomplex X I).sc n).homologyπ (hE.cyclesIso.inv c)
  have hv := augmentedInjectiveResolutionExtValue_eq_homologyData X I n z
  have hπ := ConcreteCategory.congr_hom hE.homologyπ_comp_homologyIso_hom
    (hE.cyclesIso.inv c)
  change hE.homologyIso.hom z = hE.π (hE.cyclesIso.hom (hE.cyclesIso.inv c)) at hπ
  have hc := ConcreteCategory.congr_hom hE.cyclesIso.inv_hom_id c
  change hE.cyclesIso.hom (hE.cyclesIso.inv c) = c at hc
  rw [hc] at hπ
  exact hv.trans hπ

/-- The actual resolution map over `g` transports computed Ext values by
postcomposition with the native degree-zero Ext class of `g`. -/
theorem augmentedInjectiveResolutionExtValue_naturality (X : C) {Y Y' : C}
    (I : InjectiveResolution Y) (I' : InjectiveResolution Y') (n : ℕ) {g : Y ⟶ Y'}
    (φ : InjectiveResolution.Hom I I' g)
    (z : (((preadditiveCoyoneda.obj (Opposite.op X)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I.cocomplex).homology n) :
    augmentedInjectiveResolutionExtValue X I' n
      (HomologicalComplex.homologyMap
        (((preadditiveCoyoneda.obj (Opposite.op X)).mapHomologicalComplex
          (ComplexShape.up ℕ)).map φ.hom) n z) =
    (augmentedInjectiveResolutionExtValue X I n z).comp (Abelian.Ext.mk₀ g) (add_zero n) := by
  let F := preadditiveCoyoneda.obj (Opposite.op X)
  have h := F.augmentedResolutionToRightDerivedHom_naturality
    I.ι I'.ι g φ.hom φ.ι_comp_hom n
  have hz := ConcreteCategory.congr_hom h z
  change F.augmentedResolutionToRightDerivedHom I'.cocomplex I'.ι n
    (HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) n z) =
    (F.rightDerived n).map g (F.augmentedResolutionToRightDerivedHom I.cocomplex I.ι n z) at hz
  change rightDerivedCoyonedaObjAddEquiv X I' n
    (F.augmentedResolutionToRightDerivedHom I'.cocomplex I'.ι n _) = _
  rw [hz]
  exact rightDerivedCoyonedaObjAddEquiv_naturality X I n I' φ
    (F.augmentedResolutionToRightDerivedHom I.cocomplex I.ι n z)

end CategoryTheory.DerivedCoyoneda
