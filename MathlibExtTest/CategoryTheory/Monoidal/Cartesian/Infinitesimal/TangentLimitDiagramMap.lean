/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.TangentLimits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-! A map between two cospans changes both tangent paths and both base coordinates.
The two routes use the actual bundle map and the actual map of stagewise limits. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed PointedTangent

namespace TangentLimitDiagramMapTest

private def atFalse : 𝟙_ Type ⟶ Bool := ↾fun _ ↦ false
private def f : (ℕ : Type) ⟶ ℕ := ↾fun n ↦ 2 * n + 1
private def g : (ℕ : Type) ⟶ ℕ := ↾fun n ↦ n + 3
private def p : (ℕ : Type) ⟶ ℕ := ↾fun n ↦ n + 1
private def q : (ℕ : Type) ⟶ ℕ := ↾fun n ↦ n + 2
private abbrev F := cospan f g
private abbrev G := cospan p q
private abbrev H := ihom (Bool : Type)
private abbrev L := WalkingCospan.left
private abbrev R := WalkingCospan.right

private def leftShift : (ℕ : Type) ⟶ ℕ := ↾fun n ↦ 2 * n + 4
private def rightShift : (ℕ : Type) ⟶ ℕ := ↾fun n ↦ n + 5
private def apexShift : (ℕ : Type) ⟶ ℕ := ↾fun n ↦ n + 4

private def τ : F ⟶ G := cospanHomMk apexShift leftShift rightShift
  (by
    apply ConcreteCategory.hom_ext
    intro n
    change ℕ at n
    change 2 * n + 1 + 4 = 2 * n + 4 + 1
    omega)
  (by
    apply ConcreteCategory.hom_ext
    intro n
    change ℕ at n
    change n + 3 + 4 = n + 5 + 2
    omega)

private abbrev baseMap := limMap τ
private abbrev tangentMap := limMap (Functor.whiskerRight τ H)
private abbrev baseBundle (K : WalkingCospan ⥤ Type) :=
  Arrow.mk ((projection atFalse).app (limit K))
private abbrev limitBundle (K : WalkingCospan ⥤ Type) :=
  Arrow.mk (limMap (diagramProjection atFalse K))

private def bundleArrow : baseBundle F ⟶ baseBundle G :=
  Arrow.homMk (bundleMap atFalse baseMap).left baseMap
    ((projection atFalse).naturality baseMap)

private def stageArrow : limitBundle F ⟶ limitBundle G :=
  Arrow.homMk tangentMap baseMap (by
    apply limit.hom_ext
    intro j
    change (tangentMap ≫ limMap (diagramProjection atFalse G)) ≫ limit.π G j =
      (limMap (diagramProjection atFalse F) ≫ baseMap) ≫ limit.π G j
    simp only [Category.assoc, limMap_π, limMap_π_assoc, diagramProjection_app,
      Functor.whiskerRight_app]
    exact congrArg (limit.π (F ⋙ H) j ≫ ·) ((projection atFalse).naturality (τ.app j)))

private abbrev direct : baseBundle F ⟶ limitBundle G :=
  bundleArrow ≫ (bundleLimitIso atFalse G).hom
private abbrev staged : baseBundle F ⟶ limitBundle G :=
  (bundleLimitIso atFalse F).hom ≫ stageArrow

private def leftPath : (Bool : Type) ⟶ ℕ := ↾fun d ↦ if d then 8 else 5
private def rightPath : (Bool : Type) ⟶ ℕ := ↾fun d ↦ if d then 14 else 8

private theorem agrees : leftPath ≫ f = rightPath ≫ g := by
  apply ConcreteCategory.hom_ext
  intro d
  cases d <;> rfl

private def sourcePath : (Bool : Type) ⟶ limit F := pullback.lift leftPath rightPath agrees
private def seed : 𝟙_ Type ⟶ H.obj (limit F) := curry' sourcePath
private abbrev seedBase := seed ≫ (projection atFalse).app (limit F)

private theorem sourceLeft : sourcePath ≫ (limit.π F L ≫ τ.app L) = leftPath ≫ leftShift := by
  change sourcePath ≫ (pullback.fst f g ≫ leftShift) = _
  rw [← Category.assoc, sourcePath, pullback.lift_fst]

private theorem sourceRight : sourcePath ≫ (limit.π F R ≫ τ.app R) = rightPath ≫ rightShift := by
  change sourcePath ≫ (pullback.snd f g ≫ rightShift) = _
  rw [← Category.assoc, sourcePath, pullback.lift_snd]

private theorem directLeg (j : WalkingCospan) :
    direct.left ≫ limit.π (G ⋙ H) j = H.map (limit.π F j ≫ τ.app j) := by
  change (H.map baseMap ≫ (bundleLimitIso atFalse G).hom.left) ≫ limit.π (G ⋙ H) j = _
  rw [Category.assoc, bundleLimitIso_hom_π, ← H.map_comp, limMap_π]

private theorem stagedLeg (j : WalkingCospan) :
    staged.left ≫ limit.π (G ⋙ H) j = H.map (limit.π F j ≫ τ.app j) := by
  change ((bundleLimitIso atFalse F).hom.left ≫ tangentMap) ≫ limit.π (G ⋙ H) j = _
  rw [Category.assoc, limMap_π, ← Category.assoc, bundleLimitIso_hom_π,
    Functor.whiskerRight_app, ← H.map_comp]

private theorem directPath (j : WalkingCospan) :
    uncurry' ((seed ≫ direct.left) ≫ limit.π (G ⋙ H) j) =
      sourcePath ≫ (limit.π F j ≫ τ.app j) := by
  rw [Category.assoc, directLeg, uncurry'_map, seed, uncurry'_curry']

private theorem stagedPath (j : WalkingCospan) :
    uncurry' ((seed ≫ staged.left) ≫ limit.π (G ⋙ H) j) =
      sourcePath ≫ (limit.π F j ≫ τ.app j) := by
  rw [Category.assoc, stagedLeg, uncurry'_map, seed, uncurry'_curry']

private def readPaths (route : baseBundle F ⟶ limitBundle G) :=
  (uncurry' ((seed ≫ route.left) ≫ limit.π (G ⋙ H) L) false,
    uncurry' ((seed ≫ route.left) ≫ limit.π (G ⋙ H) L) true,
    uncurry' ((seed ≫ route.left) ≫ limit.π (G ⋙ H) R) false,
    uncurry' ((seed ≫ route.left) ≫ limit.π (G ⋙ H) R) true)

example : readPaths direct = ((14, 20, 13, 19) : ℕ × ℕ × ℕ × ℕ) := by
  rw [readPaths, directPath L, directPath R, sourceLeft, sourceRight]
  rfl

example : readPaths staged = ((14, 20, 13, 19) : ℕ × ℕ × ℕ × ℕ) := by
  rw [readPaths, stagedPath L, stagedPath R, sourceLeft, sourceRight]
  rfl

private theorem seedEval : seedBase PUnit.unit = sourcePath false := by
  change uncurry' seed false = _
  rw [seed, uncurry'_curry']

private theorem directBase (j : WalkingCospan) :
    direct.right ≫ limit.π G j = limit.π F j ≫ τ.app j := by
  change (baseMap ≫ 𝟙 (limit G)) ≫ limit.π G j = _
  rw [Category.comp_id, limMap_π]

private theorem stagedBase (j : WalkingCospan) :
    staged.right ≫ limit.π G j = limit.π F j ≫ τ.app j := by
  change (𝟙 (limit F) ≫ baseMap) ≫ limit.π G j = _
  rw [Category.id_comp, limMap_π]

private def readBase (route : baseBundle F ⟶ limitBundle G) :=
  ((route.right ≫ limit.π G L) (seedBase PUnit.unit),
    (route.right ≫ limit.π G R) (seedBase PUnit.unit))

example : readBase direct = ((14, 13) : ℕ × ℕ) := by
  simp only [readBase, directBase, seedEval]
  change ((sourcePath ≫ (limit.π F L ≫ τ.app L)) false,
    (sourcePath ≫ (limit.π F R ≫ τ.app R)) false) = _
  rw [sourceLeft, sourceRight]
  rfl

example : readBase staged = ((14, 13) : ℕ × ℕ) := by
  simp only [readBase, stagedBase, seedEval]
  change ((sourcePath ≫ (limit.π F L ≫ τ.app L)) false,
    (sourcePath ≫ (limit.π F R ≫ τ.app R)) false) = _
  rw [sourceLeft, sourceRight]
  rfl

end TangentLimitDiagramMapTest
