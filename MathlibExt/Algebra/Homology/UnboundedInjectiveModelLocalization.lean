/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.UnboundedInjectiveModels
public import MathlibExt.Algebra.Homology.KInjectiveNativePaths
public import Mathlib.CategoryTheory.Localization.OfQuotient
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Constructor

/-!
# Generic unbounded cochain-model localization and Guitart derivability

For an arbitrary abelian category with enough injectives and exact countable
products, the actual generic cochain models carry the constructed mono-QI
units and literal resolution maps. Native K-injective target bijections make
their actual Q functor full, while the constructed units make it essentially
surjective. Native path objects preserve the exact model conditions and
explain equality of maps under Q.

Native path-object localization then earns localized equivalence. The actual
generic object/arrow/common-span data satisfy the native derivability
constructor, giving Guitart exactness without an input model-existence or
localized-equivalence class.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite HomotopicalAlgebra

namespace CochainComplex.UnboundedInjectiveModelLocalization

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits

abbrev Models := UnboundedInjectiveModels.Models (C := C)
abbrev Φ := UnboundedInjectiveModels.localizer (C := C)
abbrev W := UnboundedInjectiveModels.W (C := C)
abbrev modelW := UnboundedInjectiveModels.modelW (C := C)

def toDerived : Models (C := C) ⥤ DerivedCategory C := (Φ (C := C)).functor ⋙ DerivedCategory.Q

instance toDerived_full : (toDerived (C := C)).Full where
  map_surjective {I J} f := by
    let Q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
    let e := DerivedCategory.quotientCompQhIso C
    obtain ⟨uH, hu⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (Q.obj I.obj) J.obj).surjective
      (e.hom.app I.obj ≫ f ≫ e.inv.app J.obj)
    obtain ⟨u, rfl⟩ := Q.map_surjective uH
    refine ⟨ObjectProperty.homMk u, ?_⟩
    change DerivedCategory.Q.map u = f
    apply (cancel_epi (e.hom.app I.obj)).1
    rw [← e.hom.naturality u, hu]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

instance toDerived_essSurj : (toDerived (C := C)).EssSurj where
  mem_essImage X := by
    let I := DerivedCategory.Q.objPreimage X
    haveI := SmartInjectiveModel.unit_quasiIso I
    exact ⟨UnboundedInjectiveModels.object I,
      ⟨(asIso (DerivedCategory.Q.map (SmartInjectiveModel.unit I))).symm ≪≫
        DerivedCategory.Q.objObjPreimageIso X⟩⟩

theorem toDerived_inverts : (modelW (C := C)).IsInvertedBy (toDerived (C := C)) := by
  intro I J f hf
  exact Localization.inverts DerivedCategory.Q (W (C := C)) f.hom hf

def pathModel (J : Models (C := C)) : Models (C := C) :=
  ⟨J.obj.pathObject, ⟨KInjectiveNativePaths.path_isKInjective J.obj,
    fun i => KInjectiveNativePaths.path_degree_injective J.obj i⟩⟩

def prepath (J : Models (C := C)) : PrepathObject J where
  P := pathModel J
  p₀ := ObjectProperty.homMk (HomologicalComplex.pathObject.π₀ J.obj)
  p₁ := ObjectProperty.homMk (HomologicalComplex.pathObject.π₁ J.obj)
  ι := ObjectProperty.homMk (HomologicalComplex.pathObject.ι J.obj)
  ι_p₀ := by apply ObjectProperty.hom_ext; exact HomologicalComplex.pathObject.π₀_ι J.obj
  ι_p₁ := by apply ObjectProperty.hom_ext; exact HomologicalComplex.pathObject.π₁_ι J.obj

theorem explain_equality {I J : Models (C := C)} (f g : I ⟶ J)
    (h : (toDerived (C := C)).map f = (toDerived (C := C)).map g) :
    ∃ (P : PrepathObject J) (_ : P.RightHomotopy f g), modelW (C := C) P.ι := by
  let hh := KInjectiveNativePaths.homotopyOfQEquality f.hom g.hom h
  refine ⟨prepath J, ?_, KInjectiveNativePaths.inclusion_quasiIso J.obj⟩
  exact
    { h := ObjectProperty.homMk (HomologicalComplex.pathObject.lift f.hom g.hom hh)
      h₀ := by
        apply ObjectProperty.hom_ext
        exact HomologicalComplex.pathObject.lift_π₀ f.hom g.hom hh
      h₁ := by
        apply ObjectProperty.hom_ext
        exact HomologicalComplex.pathObject.lift_π₁ f.hom g.hom hh }

theorem toDerived_isLocalization : (toDerived (C := C)).IsLocalization (modelW (C := C)) :=
  Functor.isLocalization_of_essSurj_of_full_of_exists_pathObjects (toDerived (C := C))
    (modelW (C := C)) (toDerived_inverts (C := C)) (explain_equality (C := C))

theorem isLocalizedEquivalence : (Φ (C := C)).IsLocalizedEquivalence := by
  haveI : ((Φ (C := C)).functor ⋙ DerivedCategory.Q).IsLocalization (modelW (C := C)) :=
    toDerived_isLocalization (C := C)
  exact LocalizerMorphism.IsLocalizedEquivalence.of_isLocalization_of_isLocalization (Φ (C := C)) DerivedCategory.Q

theorem isRightDerivabilityStructure : (Φ (C := C)).IsRightDerivabilityStructure := by
  haveI : (Φ (C := C)).HasRightResolutions := fun I => UnboundedInjectiveModels.nonempty_rightResolution I
  haveI : (Φ (C := C)).arrow.HasRightResolutions := by
    rintro ⟨I, J, f⟩
    exact UnboundedInjectiveModels.nonempty_arrowRightResolution f
  haveI (I : CochainComplex C ℤ) : IsConnected ((Φ (C := C)).RightResolution I) :=
    UnboundedInjectiveModels.rightResolution_isConnected I
  haveI := isLocalizedEquivalence (C := C)
  exact LocalizerMorphism.IsRightDerivabilityStructure.mk' (Φ (C := C))

theorem canonicalGuitartExact :
    TwoSquare.GuitartExact (((Φ (C := C)).catCommSq (modelW (C := C)).Q (W (C := C)).Q).iso).hom :=
  (isRightDerivabilityStructure (C := C)).guitartExact'

/-- This is the same actual model inclusion followed by native Q. -/
def nativeSquareIso : (Φ (C := C)).functor ⋙ DerivedCategory.Q ≅
    toDerived (C := C) ⋙ 𝟭 (DerivedCategory C) :=
  (Functor.rightUnitor (toDerived (C := C))).symm

/-- The earned Guitart property applies to the actual native Q used by
the constructed unbounded right-derived units, as well as canonical W.Q. -/
theorem nativeGuitartExact : TwoSquare.GuitartExact (nativeSquareIso (C := C)).hom := by
  haveI := isRightDerivabilityStructure (C := C)
  haveI := toDerived_isLocalization (C := C)
  exact (Φ (C := C)).guitartExact_of_isRightDerivabilityStructure'
    (toDerived (C := C)) DerivedCategory.Q (𝟭 (DerivedCategory C)) (nativeSquareIso (C := C))

end CochainComplex.UnboundedInjectiveModelLocalization
