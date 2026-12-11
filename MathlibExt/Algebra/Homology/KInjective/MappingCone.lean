/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.KInjective.DegreewiseSplit

/-!
# Mapping cones of K-injectives

The native mapping-cone triangle in the homotopy category gives all three
closure implications. Integer shifts preserve K-injectivity.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C]
  {K L : CochainComplex C ℤ}

/-- The mapping cone of a map between K-injectives is K-injective. -/
lemma isKInjective_mappingCone (φ : K ⟶ L)
    (hK : K.IsKInjective) (hL : L.IsKInjective) : (mappingCone φ).IsKInjective := by
  rw [isKInjective_iff_rightOrthogonal]
  exact ((HomotopyCategory.subcategoryAcyclic C).rightOrthogonal).ext_of_isTriangulatedClosed₃
    (mappingCone.triangleh φ) (HomotopyCategory.mappingCone_triangleh_distinguished φ)
    ((isKInjective_iff_rightOrthogonal K).1 hK)
    ((isKInjective_iff_rightOrthogonal L).1 hL)

/-- If the target and mapping cone are K-injective, then the source is K-injective. -/
lemma isKInjective_of_mappingCone₂₃ (φ : K ⟶ L)
    (hL : L.IsKInjective) (hCone : (mappingCone φ).IsKInjective) : K.IsKInjective := by
  rw [isKInjective_iff_rightOrthogonal]
  exact ((HomotopyCategory.subcategoryAcyclic C).rightOrthogonal).ext_of_isTriangulatedClosed₁
    (mappingCone.triangleh φ) (HomotopyCategory.mappingCone_triangleh_distinguished φ)
    ((isKInjective_iff_rightOrthogonal L).1 hL)
    ((isKInjective_iff_rightOrthogonal (mappingCone φ)).1 hCone)

/-- If the source and mapping cone are K-injective, then the target is K-injective. -/
lemma isKInjective_of_mappingCone₁₃ (φ : K ⟶ L)
    (hK : K.IsKInjective) (hCone : (mappingCone φ).IsKInjective) : L.IsKInjective := by
  rw [isKInjective_iff_rightOrthogonal]
  exact ((HomotopyCategory.subcategoryAcyclic C).rightOrthogonal).ext_of_isTriangulatedClosed₂
    (mappingCone.triangleh φ) (HomotopyCategory.mappingCone_triangleh_distinguished φ)
    ((isKInjective_iff_rightOrthogonal K).1 hK)
    ((isKInjective_iff_rightOrthogonal (mappingCone φ)).1 hCone)

/-- Every integer shift of the mapping cone of a map between K-injectives is
K-injective. -/
lemma isKInjective_shifted_mappingCone (φ : K ⟶ L) (n : ℤ)
    (hK : K.IsKInjective) (hL : L.IsKInjective) : ((mappingCone φ)⟦n⟧).IsKInjective :=
  (isKInjective_shift_iff (mappingCone φ) n).2 (isKInjective_mappingCone φ hK hL)

/-- The mapping cone of a map into an integer shift of a K-injective target is
K-injective when the source is K-injective. -/
lemma isKInjective_mappingCone_to_shift (n : ℤ) (φ : K ⟶ L⟦n⟧)
    (hK : K.IsKInjective) (hL : L.IsKInjective) : (mappingCone φ).IsKInjective :=
  isKInjective_mappingCone φ hK ((isKInjective_shift_iff L n).2 hL)

end CochainComplex
