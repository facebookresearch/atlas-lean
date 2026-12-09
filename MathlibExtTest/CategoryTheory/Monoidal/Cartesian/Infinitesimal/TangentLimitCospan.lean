/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.TangentLimits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-! Two independently specified paths in a cospan agree after applying its distinct arrows.
The chosen tangent bundle comparison retains both paths and reads their common base. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed PointedTangent

namespace PointedTangentLimitCospanTest

private def atFalse : 𝟙_ Type ⟶ Bool := ↾fun _ ↦ false
private def f : (ℕ : Type) ⟶ ℕ := ↾fun n ↦ 2 * n + 1
private def g : (ℕ : Type) ⟶ ℕ := ↾fun n ↦ n + 3
private abbrev F := cospan f g
private abbrev H := ihom (Bool : Type)
private abbrev A := WalkingCospan.left
private abbrev B := WalkingCospan.right

private def leftPath : (Bool : Type) ⟶ ℕ := ↾fun d ↦ if d then 7 else 3
private def rightPath : (Bool : Type) ⟶ ℕ := ↾fun d ↦ if d then 12 else 4

example : f 0 = 1 ∧ g 0 = 3 := ⟨rfl, rfl⟩

private theorem agrees : leftPath ≫ f = rightPath ≫ g := by
  apply ConcreteCategory.hom_ext
  intro d
  cases d <;> rfl

private def sourcePath : (Bool : Type) ⟶ limit F := pullback.lift leftPath rightPath agrees
private def source : 𝟙_ Type ⟶ H.obj (limit F) := curry' sourcePath
private abbrev comparison := (bundleLimitIso atFalse F).hom
private def target : 𝟙_ Type ⟶ limit (F ⋙ H) := source ≫ comparison.left

private theorem totalLeg (j : WalkingCospan) :
    target ≫ limit.π (F ⋙ H) j = source ≫ H.map (limit.π F j) := by
  unfold target
  rw [Category.assoc]
  refine congrArg (source ≫ ·) ?_
  change limit.lift (F ⋙ H) (H.mapCone (limit.cone F)) ≫ limit.π (F ⋙ H) j = _
  exact limit.lift_π (H.mapCone (limit.cone F)) j

private theorem leftRead : uncurry' (target ≫ limit.π (F ⋙ H) A) = leftPath := by
  rw [totalLeg, uncurry'_map, source, uncurry'_curry']
  exact pullback.lift_fst _ _ _

private theorem rightRead : uncurry' (target ≫ limit.π (F ⋙ H) B) = rightPath := by
  rw [totalLeg, uncurry'_map, source, uncurry'_curry']
  exact pullback.lift_snd _ _ _

example :
    (uncurry' (target ≫ limit.π (F ⋙ H) A) false,
      uncurry' (target ≫ limit.π (F ⋙ H) A) true,
      uncurry' (target ≫ limit.π (F ⋙ H) B) false,
      uncurry' (target ≫ limit.π (F ⋙ H) B) true) = ((3, 7, 4, 12) : ℕ × ℕ × ℕ × ℕ) := by
  rw [leftRead, rightRead]
  rfl

private def sourceBase : 𝟙_ Type ⟶ limit F := source ≫ (projection atFalse).app (limit F)
private def baseImage : 𝟙_ Type ⟶ limit F := sourceBase ≫ comparison.right
private def stageBase : 𝟙_ Type ⟶ limit F := target ≫ limMap (diagramProjection atFalse F)

private theorem evalPoint {X : Type} (p : 𝟙_ Type ⟶ H.obj X) :
    (p ≫ (projection atFalse).app X) PUnit.unit = uncurry' p false := rfl

private theorem atBase (j : WalkingCospan) :
    (baseImage ≫ limit.π F j) PUnit.unit = (sourcePath ≫ limit.π F j) false := by
  change ((source ≫ (projection atFalse).app (limit F)) ≫ limit.π F j) PUnit.unit = _
  have h := evalPoint source
  rw [source, uncurry'_curry'] at h
  exact congrArg (limit.π F j) h

private theorem atStageBase (j : WalkingCospan) :
    (stageBase ≫ limit.π F j) PUnit.unit = uncurry' (target ≫ limit.π (F ⋙ H) j) false := by
  unfold stageBase
  rw [Category.assoc, limMap_π, ← Category.assoc]
  exact evalPoint (target ≫ limit.π (F ⋙ H) j)

example : ((baseImage ≫ limit.π F A) PUnit.unit, (baseImage ≫ limit.π F B) PUnit.unit) =
    ((3, 4) : ℕ × ℕ) := by
  rw [atBase, atBase]
  change ((sourcePath ≫ pullback.fst f g) false, (sourcePath ≫ pullback.snd f g) false) = _
  rw [sourcePath, pullback.lift_fst, pullback.lift_snd]
  rfl

example : ((stageBase ≫ limit.π F A) PUnit.unit, (stageBase ≫ limit.π F B) PUnit.unit) =
    ((3, 4) : ℕ × ℕ) := by
  rw [atStageBase, atStageBase, leftRead, rightRead]
  rfl

end PointedTangentLimitCospanTest
