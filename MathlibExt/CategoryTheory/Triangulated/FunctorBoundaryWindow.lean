/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Native boundary windows of triangle functors

The native shifted homological maps and connecting homomorphism form a
three-arrow window functor on triangles. Triangle-functor transformations
preserve the boundary as a natural-transformation square, in both directions
of an earned triangle-functor isomorphism.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u₁ u₂ u₃ v₁ v₂ v₃

namespace CategoryTheory.Triangle

variable {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ]
  {A : Type u₂} [Category.{v₂} A]
  {J : Type u₃} [Category.{v₃} J]
  (H : C ⥤ A) [H.ShiftSequence ℤ]

/-- The actual native homological boundary window, functorially on triangle maps. -/
def homologyBoundaryWindowFunctor (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    Triangle C ⥤ ComposableArrows A 3 where
  obj T := ComposableArrows.mk₃
    ((H.shift n₀).map T.mor₁) ((H.shift n₀).map T.mor₂)
    (H.homologySequenceδ T n₀ n₁ h)
  map {T U} φ := ComposableArrows.homMk₃
    ((H.shift n₀).map φ.hom₁) ((H.shift n₀).map φ.hom₂)
    ((H.shift n₀).map φ.hom₃) ((H.shift n₁).map φ.hom₁)
    (by rw [← Functor.map_comp, φ.comm₁, Functor.map_comp])
    (by rw [← Functor.map_comp, φ.comm₂, Functor.map_comp])
    (H.homologySequenceδ_naturality φ n₀ n₁ h).symm
  map_id T := by
    apply ComposableArrows.hom_ext₃ <;> simp
  map_comp φ ψ := by
    apply ComposableArrows.hom_ext₃ <;> simp [Functor.map_comp]

/-- The window's first component is the native shifted ordinary map. -/
@[simp]
theorem homologyBoundaryWindowFunctor_map_first
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) {T U : Triangle C} (φ : T ⟶ U) :
    ComposableArrows.app' ((homologyBoundaryWindowFunctor H n₀ n₁ h).map φ) 0 =
      (H.shift n₀).map φ.hom₁ := rfl

/-- The window's last component is the target-degree map of the same first leg. -/
@[simp]
theorem homologyBoundaryWindowFunctor_map_last
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) {T U : Triangle C} (φ : T ⟶ U) :
    ComposableArrows.app' ((homologyBoundaryWindowFunctor H n₀ n₁ h).map φ) 3 =
      (H.shift n₁).map φ.hom₁ := rfl

/-- The native connecting map is a natural transformation on an actual
triangle functor, with its original shift indices. -/
def homologyBoundaryNatTrans (T : J ⥤ Triangle C)
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (T ⋙ Triangle.π₃) ⋙ H.shift n₀ ⟶
      (T ⋙ Triangle.π₁) ⋙ H.shift n₁ where
  app j := H.homologySequenceδ (T.obj j) n₀ n₁ h
  naturality _ _ f := H.homologySequenceδ_naturality (T.map f) n₀ n₁ h

/-- A genuine triangle-functor transformation preserves the native boundary
as a square of natural transformations, before any chosen coordinates. -/
@[reassoc]
theorem homologyBoundaryNatTrans_comparison {T U : J ⥤ Triangle C}
    (α : T ⟶ U) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    whiskerRight (whiskerRight α Triangle.π₃) (H.shift n₀) ≫
        homologyBoundaryNatTrans H U n₀ n₁ h =
      homologyBoundaryNatTrans H T n₀ n₁ h ≫
        whiskerRight (whiskerRight α Triangle.π₁) (H.shift n₁) := by
  apply NatTrans.ext
  funext j
  exact H.homologySequenceδ_naturality (α.app j) n₀ n₁ h

end CategoryTheory.Triangle
