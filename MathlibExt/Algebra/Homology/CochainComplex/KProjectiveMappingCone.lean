/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.KProjectiveDegreewiseSplit

/-!
# Mapping cones and shifts of K-projectives

The native mapping-cone triangle gives all three K-projectivity implications
by the left orthogonal of the acyclic complexes. Native integer-shift
invariance then gives shifted-cone closure. These statements concern actual
K-projective complexes and do not transfer the property across arbitrary
quasi-isomorphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {K L : CochainComplex C ℤ}

/-- The native mapping cone of a map between K-projectives is K-projective. -/
theorem isKProjective_mappingCone (φ : K ⟶ L)
    (hK : K.IsKProjective) (hL : L.IsKProjective) : (mappingCone φ).IsKProjective := by
  rw [isKProjective_iff_leftOrthogonal]
  exact ((HomotopyCategory.subcategoryAcyclic C).leftOrthogonal).ext_of_isTriangulatedClosed₃
    (mappingCone.triangleh φ) (HomotopyCategory.mappingCone_triangleh_distinguished φ)
    ((isKProjective_iff_leftOrthogonal K).1 hK)
    ((isKProjective_iff_leftOrthogonal L).1 hL)

/-- If the target and native mapping cone are K-projective, so is the source. -/
theorem isKProjective_of_mappingCone₂₃ (φ : K ⟶ L)
    (hL : L.IsKProjective) (hCone : (mappingCone φ).IsKProjective) : K.IsKProjective := by
  rw [isKProjective_iff_leftOrthogonal]
  exact ((HomotopyCategory.subcategoryAcyclic C).leftOrthogonal).ext_of_isTriangulatedClosed₁
    (mappingCone.triangleh φ) (HomotopyCategory.mappingCone_triangleh_distinguished φ)
    ((isKProjective_iff_leftOrthogonal L).1 hL)
    ((isKProjective_iff_leftOrthogonal (mappingCone φ)).1 hCone)

/-- If the source and native mapping cone are K-projective, so is the target. -/
theorem isKProjective_of_mappingCone₁₃ (φ : K ⟶ L)
    (hK : K.IsKProjective) (hCone : (mappingCone φ).IsKProjective) : L.IsKProjective := by
  rw [isKProjective_iff_leftOrthogonal]
  exact ((HomotopyCategory.subcategoryAcyclic C).leftOrthogonal).ext_of_isTriangulatedClosed₂
    (mappingCone.triangleh φ) (HomotopyCategory.mappingCone_triangleh_distinguished φ)
    ((isKProjective_iff_leftOrthogonal K).1 hK)
    ((isKProjective_iff_leftOrthogonal (mappingCone φ)).1 hCone)

/-- Every integer shift of the actual cone of a map between K-projectives
is K-projective through the native shift invariance. -/
theorem isKProjective_shifted_mappingCone (φ : K ⟶ L) (n : ℤ)
    (hK : K.IsKProjective) (hL : L.IsKProjective) : ((mappingCone φ)⟦n⟧).IsKProjective :=
  (isKProjective_shift_iff (mappingCone φ) n).2 (isKProjective_mappingCone φ hK hL)

end CochainComplex
