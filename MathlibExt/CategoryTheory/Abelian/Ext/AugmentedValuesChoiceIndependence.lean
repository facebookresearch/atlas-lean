/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.AugmentedInjectiveResolutionValues
public import MathlibExt.CategoryTheory.Abelian.Ext.SizeEquiv
public import MathlibExt.CategoryTheory.Abelian.RightDerived.Precomposition

/-!
# Choice independence of augmented Ext values

The supplied-resolution calculation has the same components as the canonical
right-derived Coyoneda comparison. Changing the supplied injective resolution
preserves a computed value when its class is transported by the canonical
cohomology comparison. Two actual resolution lifts of the same object map also
give the same computed value. Ext carrier transport preserves the calculation
of each represented cocycle without identifying the independent universes.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w wD

namespace CategoryTheory.DerivedCoyoneda

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasInjectiveResolutions C] [HasExt.{v} C]

/-- In every degree, the right-derived-to-Ext additive equivalence is
independent of the supplied injective resolution. -/
theorem rightDerivedCoyonedaObjAddEquiv_resolution_eq (X : C) {Y : C}
    (I I' : InjectiveResolution Y) (n : ℕ) :
    rightDerivedCoyonedaObjAddEquiv X I n =
      rightDerivedCoyonedaObjAddEquiv X I' n := by
  apply AddEquiv.ext
  intro a
  let φ := InjectiveResolution.descHom (𝟙 Y) I I'
  have h := rightDerivedCoyonedaObjAddEquiv_naturality X I n I' φ a
  rw [CategoryTheory.Functor.map_id, Abelian.Ext.comp_mk₀_id] at h
  change rightDerivedCoyonedaObjAddEquiv X I' n a =
    rightDerivedCoyonedaObjAddEquiv X I n a at h
  exact h.symm

/-- A supplied-resolution calculation evaluates the actual component of the
canonical right-derived Coyoneda-to-Ext natural isomorphism. -/
theorem rightDerivedCoyonedaObjAddEquiv_eq_canonical_component (X : C) {Y : C}
    (I : InjectiveResolution Y) (n : ℕ)
    (a : ((preadditiveCoyoneda.obj (Opposite.op X)).rightDerived n).obj Y) :
    rightDerivedCoyonedaObjAddEquiv X I n a =
      (Abelian.rightDerivedCoyonedaIsoExtFunctorObj X n).hom.app Y a := by
  change rightDerivedCoyonedaObjAddEquiv X I n a =
    rightDerivedCoyonedaObjAddEquiv X (injectiveResolution Y) n a
  exact congrArg (fun e => e a)
    (rightDerivedCoyonedaObjAddEquiv_resolution_eq X I (injectiveResolution Y) n)

/-- Changing the supplied resolution preserves the computed value of the
class transported by the canonical cohomology comparison in the same degree. -/
theorem augmentedInjectiveResolutionExtValue_comparison (X : C) {Y : C}
    (I I' : InjectiveResolution Y) (n : ℕ)
    (z : (((preadditiveCoyoneda.obj (Opposite.op X)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I.cocomplex).homology n) :
    augmentedInjectiveResolutionExtValue X I' n
      ((InjectiveResolution.cohomologyComparisonIso I I'
        (preadditiveCoyoneda.obj (Opposite.op X)) n).hom z) =
    augmentedInjectiveResolutionExtValue X I n z := by
  let F := preadditiveCoyoneda.obj (Opposite.op X)
  let φ := InjectiveResolution.descHom (𝟙 Y) I I'
  have hm : (InjectiveResolution.cohomologyComparisonIso I I' F n).hom =
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom) n :=
    InjectiveResolution.cohomologyComparisonIso_hom_eq_map φ F n
  have h := augmentedInjectiveResolutionExtValue_naturality X I I' n φ z
  rw [← hm, Abelian.Ext.comp_mk₀_id] at h
  exact h

/-- Any two augmentation-compatible resolution lifts of the same object map
give the same computed Ext value; no equality of the cochain lifts is assumed. -/
theorem augmentedInjectiveResolutionExtValue_lift_independent (X : C) {Y Y' : C}
    (I : InjectiveResolution Y) (I' : InjectiveResolution Y') (n : ℕ)
    {g : Y ⟶ Y'} (φ ψ : InjectiveResolution.Hom I I' g)
    (z : (((preadditiveCoyoneda.obj (Opposite.op X)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I.cocomplex).homology n) :
    augmentedInjectiveResolutionExtValue X I' n
      (HomologicalComplex.homologyMap
        (((preadditiveCoyoneda.obj (Opposite.op X)).mapHomologicalComplex
          (ComplexShape.up ℕ)).map φ.hom) n z) =
    augmentedInjectiveResolutionExtValue X I' n
      (HomologicalComplex.homologyMap
        (((preadditiveCoyoneda.obj (Opposite.op X)).mapHomologicalComplex
          (ComplexShape.up ℕ)).map ψ.hom) n z) :=
  (augmentedInjectiveResolutionExtValue_naturality X I I' n φ z).trans
    (augmentedInjectiveResolutionExtValue_naturality X I I' n ψ z).symm

section CarrierTransport

variable [HasExt.{w} C] [HasDerivedCategory.{wD} C]

/-- The actual augmented value of a represented cocycle is its native `extMk`
class in the independently supplied Ext carrier universe as well. -/
theorem augmentedInjectiveResolutionExtValue_cocycle_size (X : C) {Y : C}
    (I : InjectiveResolution Y) (n : ℕ) (f : X ⟶ I.cocomplex.X n)
    (hf : f ≫ I.cocomplex.d n (n + 1) = 0) :
    let hE := homologyDataExt X I n
    let c : hE.K := ⟨f, hf⟩
    Abelian.Ext.sizeEquiv.{wD, v, w, v, u} X Y n
      (augmentedInjectiveResolutionExtValue X I n
        (((mappedCocomplex X I).sc n).homologyπ (hE.cyclesIso.inv c))) =
      I.extMk.{w, v, u} f (n + 1) rfl hf := by
  have h := augmentedInjectiveResolutionExtValue_cocycle X I n f hf
  have hsize := congrArg (Abelian.Ext.sizeEquiv.{wD, v, w, v, u} X Y n) h
  exact hsize.trans
    (InjectiveResolution.extMk_sizeEquiv.{wD, v, w, v, u} I f (n + 1) rfl hf)

end CarrierTransport

end CategoryTheory.DerivedCoyoneda
