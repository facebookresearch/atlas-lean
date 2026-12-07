/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Native cone triangles of short-complex maps

The native mapping cone assigns a triangle in the homotopy category to the
first map of a short complex. Actual short-complex maps induce its native
triangle maps, and the cone identity and composition laws make this assignment
functorial. This preserves the original morphisms and signs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u v

namespace CategoryTheory.ShortComplex

variable (C : Type u) [Category.{v} C] [Abelian C]
local notation "c" => ComplexShape.up ℤ
local notation "Q" => HomotopyCategory.quotient C c

/-- The native mapping-cone triangle, functorially in actual short-complex maps. -/
def nativeConeTriangleFunctor :
    ShortComplex (CochainComplex C ℤ) ⥤ Triangle (HomotopyCategory C c) where
  obj S := CochainComplex.mappingCone.triangleh S.f
  map {S T} φ := Q.mapTriangle.map
    (CochainComplex.mappingCone.triangleMap S.f T.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm)
  map_id S := by
    apply TriangleMorphism.ext
    · change Q.map (𝟙 S.X₁) = 𝟙 _
      exact Q.map_id _
    · change Q.map (𝟙 S.X₂) = 𝟙 _
      exact Q.map_id _
    · change Q.map (CochainComplex.mappingCone.map S.f S.f (𝟙 _) (𝟙 _) _) = 𝟙 _
      rw [CochainComplex.mappingCone.map_id, Q.map_id]
  map_comp {S T U} φ ψ := by
    apply TriangleMorphism.ext
    · change Q.map (φ.τ₁ ≫ ψ.τ₁) = Q.map φ.τ₁ ≫ Q.map ψ.τ₁
      exact Q.map_comp _ _
    · change Q.map (φ.τ₂ ≫ ψ.τ₂) = Q.map φ.τ₂ ≫ Q.map ψ.τ₂
      exact Q.map_comp _ _
    · change Q.map (CochainComplex.mappingCone.map S.f U.f
        (φ.τ₁ ≫ ψ.τ₁) (φ.τ₂ ≫ ψ.τ₂) _) =
        Q.map (CochainComplex.mappingCone.map S.f T.f φ.τ₁ φ.τ₂ _) ≫
          Q.map (CochainComplex.mappingCone.map T.f U.f ψ.τ₁ ψ.τ₂ _)
      rw [CochainComplex.mappingCone.map_comp, Q.map_comp]

/-- The first native triangle component is the original first short-complex map. -/
@[simp]
theorem nativeConeTriangleFunctor_map_hom₁
    {S T : ShortComplex (CochainComplex C ℤ)} (φ : S ⟶ T) :
    ((nativeConeTriangleFunctor C).map φ).hom₁ = Q.map φ.τ₁ := rfl

/-- The second native triangle component is the original second short-complex map. -/
@[simp]
theorem nativeConeTriangleFunctor_map_hom₂
    {S T : ShortComplex (CochainComplex C ℤ)} (φ : S ⟶ T) :
    ((nativeConeTriangleFunctor C).map φ).hom₂ = Q.map φ.τ₂ := rfl

/-- The third component is the native cone map of the actual commuting square. -/
@[simp]
theorem nativeConeTriangleFunctor_map_hom₃
    {S T : ShortComplex (CochainComplex C ℤ)} (φ : S ⟶ T) :
    ((nativeConeTriangleFunctor C).map φ).hom₃ =
      Q.map (CochainComplex.mappingCone.map S.f T.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm) := rfl

end CategoryTheory.ShortComplex
