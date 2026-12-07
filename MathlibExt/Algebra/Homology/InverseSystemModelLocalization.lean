/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.KInjectiveNativePaths
public import MathlibExt.Algebra.Homology.InverseSystemSmartKInjectives
public import Mathlib.CategoryTheory.Localization.OfQuotient
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Constructor

/-!
# Actual cochain-model localization and Guitart transfer for module systems

The canonical native derived functor on actual termwise injective K-injective
system complexes is full by the native target homotopy-class bijection, and
essentially surjective by the constructed unbounded model units. Equality of
its maps gives an actual native homotopy. The original native path object
stays in this same cochain-model category, and its inclusion is a
quasi-isomorphism. The native path-object localization theorem consequently
earns localization of this exact model functor.

The actual model inclusion is therefore a localized equivalence. Constructed
literal object and arrow resolutions and connected common spans then satisfy
the native derivability constructor. This earns the old unbounded model
derivability property and its actual Guitart square, without a supplied
localized equivalence or desired derived-limit isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite HomotopicalAlgebra

namespace CochainComplex.InverseSystemModelLocalization

universe u

variable (R : Type u) [Ring R]

abbrev Sys := InverseSystemSmartKInjectives.Sys R
abbrev Models := InverseSystemUnboundedDerivedHolim.Models (C := ModuleCat.{u} R)
abbrev modelLocalizer := InverseSystemUnboundedDerivedHolim.modelLocalizer (C := ModuleCat.{u} R)
abbrev W := InverseSystemUnboundedDerivedHolim.W (C := ModuleCat.{u} R)
abbrev modelW := (W R).inverseImage (modelLocalizer R).functor

local instance : HasDerivedCategory (ModuleCat.{u} R) := HasDerivedCategory.standard
local instance : HasDerivedCategory (Sys R) := HasDerivedCategory.standard

/-- The functor is the actual model inclusion followed by the original native Q. -/
def toDerived : Models R ⥤ DerivedCategory (Sys R) := (modelLocalizer R).functor ⋙ DerivedCategory.Q

instance toDerived_full : (toDerived R).Full where
  map_surjective {I J} f := by
    let Q := HomotopyCategory.quotient (Sys R) (ComplexShape.up ℤ)
    let e := DerivedCategory.quotientCompQhIso (Sys R)
    obtain ⟨uH, hu⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (Q.obj I.obj) J.obj).surjective
      (e.hom.app I.obj ≫ f ≫ e.inv.app J.obj)
    obtain ⟨u, rfl⟩ := Q.map_surjective uH
    refine ⟨ObjectProperty.homMk u, ?_⟩
    change DerivedCategory.Q.map u = f
    apply (cancel_epi (e.hom.app I.obj)).1
    rw [← e.hom.naturality u, hu]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

instance toDerived_essSurj : (toDerived R).EssSurj where
  mem_essImage X := by
    let I := DerivedCategory.Q.objPreimage X
    haveI : QuasiIso (InverseSystemSmartKInjectives.unit R I) :=
      (InverseSystemSmartKInjectives.replacement R I).quasiIso
    exact ⟨InverseSystemSmartKInjectives.object R I,
      ⟨(asIso (DerivedCategory.Q.map (InverseSystemSmartKInjectives.unit R I))).symm ≪≫
        DerivedCategory.Q.objObjPreimageIso X⟩⟩

theorem toDerived_inverts : (modelW R).IsInvertedBy (toDerived R) := by
  intro I J f hf
  exact Localization.inverts DerivedCategory.Q (W R) f.hom hf

/-- The actual native path remains a termwise injective K-injective model. -/
def pathModel (J : Models R) : Models R :=
  ⟨J.obj.pathObject, ⟨KInjectiveNativePaths.path_isKInjective J.obj,
    fun i => KInjectiveNativePaths.path_degree_injective J.obj i⟩⟩

def prepath (J : Models R) : PrepathObject J where
  P := pathModel R J
  p₀ := ObjectProperty.homMk (HomologicalComplex.pathObject.π₀ J.obj)
  p₁ := ObjectProperty.homMk (HomologicalComplex.pathObject.π₁ J.obj)
  ι := ObjectProperty.homMk (HomologicalComplex.pathObject.ι J.obj)
  ι_p₀ := by
    apply ObjectProperty.hom_ext
    exact HomologicalComplex.pathObject.π₀_ι J.obj
  ι_p₁ := by
    apply ObjectProperty.hom_ext
    exact HomologicalComplex.pathObject.π₁_ι J.obj

theorem prepath_inclusion_quasiIso (J : Models R) : modelW R (prepath R J).ι :=
  KInjectiveNativePaths.inclusion_quasiIso J.obj

/-- Every equality under the actual native model Q has the required actual
right homotopy through this native cochain-model path object. -/
theorem explain_equality {I J : Models R} (f g : I ⟶ J)
    (h : (toDerived R).map f = (toDerived R).map g) :
    ∃ (P : PrepathObject J) (_ : P.RightHomotopy f g), modelW R P.ι := by
  let hh := KInjectiveNativePaths.homotopyOfQEquality f.hom g.hom h
  refine ⟨prepath R J, ?_, prepath_inclusion_quasiIso R J⟩
  exact
    { h := ObjectProperty.homMk (HomologicalComplex.pathObject.lift f.hom g.hom hh)
      h₀ := by
        apply ObjectProperty.hom_ext
        exact HomologicalComplex.pathObject.lift_π₀ f.hom g.hom hh
      h₁ := by
        apply ObjectProperty.hom_ext
        exact HomologicalComplex.pathObject.lift_π₁ f.hom g.hom hh }

/-- The native full/essentially-surjective path-object theorem earns this
exact cochain-model localization. -/
theorem toDerived_isLocalization : (toDerived R).IsLocalization (modelW R) :=
  Functor.isLocalization_of_essSurj_of_full_of_exists_pathObjects (toDerived R)
    (modelW R) (toDerived_inverts R) (explain_equality R)

/-- The actual cochain-model inclusion is a native localized equivalence. -/
theorem model_isLocalizedEquivalence : (modelLocalizer R).IsLocalizedEquivalence := by
  haveI : ((modelLocalizer R).functor ⋙ (DerivedCategory.Q (C := Sys R))).IsLocalization (modelW R) :=
    toDerived_isLocalization R
  exact LocalizerMorphism.IsLocalizedEquivalence.of_isLocalization_of_isLocalization
    (modelLocalizer R) (DerivedCategory.Q (C := Sys R))

/-- Literal model resolutions, their common spans and the earned localized
equivalence satisfy the native unbounded derivability constructor. -/
theorem model_isRightDerivabilityStructure : (modelLocalizer R).IsRightDerivabilityStructure := by
  haveI : (modelLocalizer R).HasRightResolutions :=
    fun I => InverseSystemSmartKInjectives.nonempty_rightResolution R I
  haveI : (modelLocalizer R).arrow.HasRightResolutions := by
    rintro ⟨I, J, f⟩
    exact InverseSystemSmartKInjectives.nonempty_arrowRightResolution R f
  haveI (I : CochainComplex (Sys R) ℤ) : IsConnected ((modelLocalizer R).RightResolution I) :=
    InverseSystemSmartKInjectives.rightResolution_isConnected R I
  haveI := model_isLocalizedEquivalence R
  exact LocalizerMorphism.IsRightDerivabilityStructure.mk' (modelLocalizer R)

/-- The native derivability field gives the actual constructed Guitart square. -/
theorem canonicalGuitartExact :
    TwoSquare.GuitartExact (((modelLocalizer R).catCommSq (modelW R).Q (W R).Q).iso).hom :=
  (model_isRightDerivabilityStructure R).guitartExact'

def nativeSquareIso : (modelLocalizer R).functor ⋙ DerivedCategory.Q ≅
    toDerived R ⋙ 𝟭 (DerivedCategory (Sys R)) :=
  (Functor.rightUnitor (toDerived R)).symm

/-- Guitart exactness is also earned for the same actual native Q used by
the unbounded right-derived inverse-limit unit. -/
theorem nativeGuitartExact : TwoSquare.GuitartExact (nativeSquareIso R).hom := by
  haveI := model_isRightDerivabilityStructure R
  haveI := toDerived_isLocalization R
  exact (modelLocalizer R).guitartExact_of_isRightDerivabilityStructure'
    (toDerived R) DerivedCategory.Q (𝟭 (DerivedCategory (Sys R))) (nativeSquareIso R)

end CochainComplex.InverseSystemModelLocalization
