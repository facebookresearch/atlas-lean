/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.TangentLimits
public import MathlibExt.CategoryTheory.Monoidal.Closed.GlobalElements

/-! Consumer tests for the chosen arrow limit comparison, including a nonconstant path in an
actual equalizer in `Type`. -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed PointedTangent

namespace PointedTangentLimitTest

noncomputable section

private def atFalse : 𝟙_ (Type) ⟶ Bool := ↾fun _ ↦ false
private def parity : (ℕ : Type) ⟶ Bool := ↾fun n ↦ n % 2 == 1
private def constFalse : (ℕ : Type) ⟶ Bool := ↾fun _ ↦ false
private abbrev diagram := parallelPair parity constFalse

/-- The path takes different even-number values at its two exponent coordinates. -/
private def evenPath : (Bool : Type) ⟶ limit diagram :=
  equalizer.lift (↾fun d : Bool ↦ if d then 8 else 2) (by
    ext d
    cases d <;> rfl)

example : uncurry' (curry' evenPath ≫ (bundleLimitIso atFalse diagram).hom.left ≫
    limit.π (diagram ⋙ ihom (Bool : Type)) WalkingParallelPair.zero) true = (8 : ℕ) := by
  rw [bundleLimitIso_hom_π, uncurry'_map, uncurry'_curry']
  change (evenPath ≫ equalizer.ι parity constFalse) true = _
  rw [evenPath, equalizer.lift_ι]
  rfl

example : (bundleLimitIso atFalse diagram).inv.left ≫
    (ihom (Bool : Type)).map (equalizer.ι parity constFalse) =
      limit.π (diagram ⋙ ihom (Bool : Type)) WalkingParallelPair.zero :=
  bundleLimitIso_inv_π atFalse diagram WalkingParallelPair.zero

example : (bundleLimitIso atFalse diagram).hom.right = 𝟙 (limit diagram) := rfl

example : (bundleLimitIso atFalse diagram).hom.left ≫ limMap (diagramProjection atFalse diagram) =
    (projection atFalse).app (limit diagram) := by
  have h := Arrow.w_mk (bundleLimitIso atFalse diagram).hom
  exact h.trans (Category.comp_id _)

section General

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {D : C} [Closed D]
  (zero : 𝟙_ C ⟶ D) {J : Type*} [Category J] {F G : J ⥤ C} [HasLimit F] [HasLimit G]

example (τ : F ⟶ G) :
    limMap (Functor.whiskerRight τ (ihom D)) ≫ (bundleLimitIso zero G).inv.left =
      (bundleLimitIso zero F).inv.left ≫ (ihom D).map (limMap τ) :=
  bundleLimitIso_inv_natural zero τ

end General

end

end PointedTangentLimitTest
