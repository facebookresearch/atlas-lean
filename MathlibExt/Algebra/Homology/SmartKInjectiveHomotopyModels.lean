/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SmartInjectiveModelMaps
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Equivalence

/-!
# Earned unbounded K-injective homotopy models of the native derived category

Native right orthogonality to acyclic complexes makes the native derived
functor fully faithful on K-injective homotopy objects. The actual product-cone
replacement supplies a K-injective model of each cochain complex, with an
earned quasi-isomorphism. Essential surjectivity of native derived localization
then earns essential surjectivity on these actual models.

The resulting equivalence uses the original native derived functor and the
constructed model units. No output equivalence is supplied as a hypothesis.
The separate native cochain-model derivability-structure instance remains a
distinct interface.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SmartKInjectiveHomotopyModels

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C] [HasDerivedCategory C]

abbrev property := (HomotopyCategory.subcategoryAcyclic C).rightOrthogonal
abbrev Models := (property (C := C)).FullSubcategory
abbrev inclusion : Models (C := C) ⥤ HomotopyCategory C (ComplexShape.up ℤ) := (property (C := C)).ι

/-- The functor is the original native derived functor on actual homotopy models. -/
def toDerived : Models (C := C) ⥤ DerivedCategory C := inclusion (C := C) ⋙ DerivedCategory.Qh

instance toDerived_faithful : (toDerived (C := C)).Faithful where
  map_injective {I J} f g h := by
    apply ObjectProperty.hom_ext
    exact (J.property.map_bijective_of_isTriangulated DerivedCategory.Qh I.obj).injective h

instance toDerived_full : (toDerived (C := C)).Full where
  map_surjective {I J} f := by
    obtain ⟨g, hg⟩ := (J.property.map_bijective_of_isTriangulated DerivedCategory.Qh I.obj).surjective f
    exact ⟨ObjectProperty.homMk g, hg⟩

/-- The actual unbounded replacement units earn a native model of every
derived object, rather than assuming this essential surjectivity. -/
instance toDerived_essSurj : (toDerived (C := C)).EssSurj where
  mem_essImage X := by
    let I := DerivedCategory.Q.objPreimage X
    haveI := SmartInjectiveModel.unit_quasiIso I
    let J : Models (C := C) :=
      ⟨(HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj (SmartInjectiveModel.model I),
        CochainComplex.IsKInjective.rightOrthogonal (SmartInjectiveModel.model I)⟩
    exact ⟨J, ⟨(DerivedCategory.quotientCompQhIso C).app (SmartInjectiveModel.model I) ≪≫
      (asIso (DerivedCategory.Q.map (SmartInjectiveModel.unit I))).symm ≪≫
      DerivedCategory.Q.objObjPreimageIso X⟩⟩

instance toDerived_isEquivalence : (toDerived (C := C)).IsEquivalence where

/-- The native derived category is consequently represented by these earned
unbounded K-injective homotopy objects. -/
def equivalence : Models (C := C) ≌ DerivedCategory C := (toDerived (C := C)).asEquivalence

end CochainComplex.SmartKInjectiveHomotopyModels
