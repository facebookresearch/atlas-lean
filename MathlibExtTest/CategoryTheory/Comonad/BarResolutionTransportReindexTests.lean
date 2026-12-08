/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Comonad.BarResolutionTransport
import all MathlibExtTest.CategoryTheory.Comonad.BarResolutionTransportTests
import all MathlibExtTest.CategoryTheory.Comonad.BarResolutionTransportTwoCellTests
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-! A one-arrow base diagram changes the payload type and its label. The original augmented
two-cell routes can be read before and after this reindexing, through a face, a degeneracy,
and the augmentation. -/

noncomputable section

open CategoryTheory Opposite Comonad SimplicialObject.Augmented

namespace BarResolutionTransportReindexTests

open BarResolutionTransportTests (G H F)
open BarResolutionTransportTwoCellTests (flagged first second start finish sourceMap targetMap)

private abbrev X := Bool × Bool
private abbrev Y := Fin 3 × Bool
private def relabel : (X : Type) ⟶ Y :=
  ↾fun p ↦ (if p.1 then 2 else 1, !p.2)

private def base : Fin 2 ⥤ Type := ComposableArrows.mk₁ relabel
private abbrev edge : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
private abbrev Δ (n : ℕ) := op (SimplexCategory.mk n)

private abbrev source := base ⋙ start ⋙ whiskeringObj (Type 0) (Type 1) flagged
private abbrev target := base ⋙ F ⋙ finish
private abbrev route₁ := Functor.whiskerLeft base (sourceMap ≫ second.hom)
private abbrev route₂ := Functor.whiskerLeft base (first.hom ≫ targetMap)
private abbrev before := source.map edge ≫ route₁.app 1
private abbrev after := route₂.app 0 ≫ target.map edge

private def input₁ : ULift.{1} (Bool × Bool × Bool × X) :=
  ULift.up (true, false, true, (true, false))

private def input₀ : ULift.{1} (Bool × Bool × X) :=
  ULift.up (false, true, (false, true))

-- The base arrow changes both the label and payload before the flag is dropped.
example : base.map edge (true, false) = ((2 : Fin 3), true) ∧
    base.map edge (false, true) = ((1 : Fin 3), false) := ⟨rfl, rfl⟩

private theorem before₁ : before.left.app (Δ 1) input₁ =
    (true, false, ULift.up ((2 : Fin 3), true)) := by
  change (((whiskeringObj (Type 0) (Type 1) flagged).map (resolutionHom G relabel)).left.app
    (Δ 1) ≫ (((sourceMap ≫ second.hom).app Y).left.app (Δ 1))) input₁ = _
  rw [whiskeringObj_map_left_app_mk, resolutionHom_left_app]
  rfl

private theorem after₁ : after.left.app (Δ 1) input₁ =
    (true, false, ULift.up ((2 : Fin 3), true)) := by
  change ((((first.hom ≫ targetMap).app X).left.app (Δ 1)) ≫
    (resolutionHom H (F.map relabel)).left.app (Δ 1)) input₁ = _
  rw [resolutionHom_left_app]
  rfl

private theorem before₀ : before.left.app (Δ 0) input₀ =
    (false, ULift.up ((1 : Fin 3), false)) := by
  change (((whiskeringObj (Type 0) (Type 1) flagged).map (resolutionHom G relabel)).left.app
    (Δ 0) ≫ (((sourceMap ≫ second.hom).app Y).left.app (Δ 0))) input₀ = _
  rw [whiskeringObj_map_left_app_mk, resolutionHom_left_app]
  rfl

private theorem after₀ : after.left.app (Δ 0) input₀ =
    (false, ULift.up ((1 : Fin 3), false)) := by
  change ((((first.hom ≫ targetMap).app X).left.app (Δ 0)) ≫
    (resolutionHom H (F.map relabel)).left.app (Δ 0)) input₀ = _
  rw [resolutionHom_left_app]
  rfl

-- Keep the outer tag in the nonzero face; the two input tags differ.
example : (before.left.app (Δ 1) ≫ (target.obj 1).left.δ (1 : Fin 2)) input₁ =
      (true, ULift.up ((2 : Fin 3), true)) ∧
    (after.left.app (Δ 1) ≫ (target.obj 1).left.δ (1 : Fin 2)) input₁ =
      (true, ULift.up ((2 : Fin 3), true)) := by
  have face : (target.obj 1).left.δ (1 : Fin 2) =
      (↾fun p : Bool × Bool × ULift.{1} Y ↦ (p.1, p.2.2)) := by
    change (resolutionBar H (F.obj Y)).map (SimplexCategory.δ (1 : Fin 2)).op = _
    rw [resolutionBar_face_one_degree_one]
    rfl
  rw [face]
  constructor
  · change ((before.left.app (Δ 1) input₁).1, (before.left.app (Δ 1) input₁).2.2) = _
    rw [before₁]
    rfl
  · change ((after.left.app (Δ 1) input₁).1, (after.left.app (Δ 1) input₁).2.2) = _
    rw [after₁]
    rfl

example : (before.left.app (Δ 0) ≫ (target.obj 1).left.σ (0 : Fin 1)) input₀ =
      (false, false, ULift.up ((1 : Fin 3), false)) ∧
    (after.left.app (Δ 0) ≫ (target.obj 1).left.σ (0 : Fin 1)) input₀ =
      (false, false, ULift.up ((1 : Fin 3), false)) := by
  have degeneracy : (target.obj 1).left.σ (0 : Fin 1) =
      (↾fun p : Bool × ULift.{1} Y ↦ (p.1, p)) := by
    change (resolutionBar H (F.obj Y)).map (SimplexCategory.σ (0 : Fin 1)).op = _
    rw [resolutionBar_degeneracy_zero]
    rfl
  rw [degeneracy]
  constructor
  · change ((before.left.app (Δ 0) input₀).1, before.left.app (Δ 0) input₀) = _
    rw [before₀]
    rfl
  · change ((after.left.app (Δ 0) input₀).1, after.left.app (Δ 0) input₀) = _
    rw [after₀]
    rfl

example : (before.left.app (Δ 0) ≫ (target.obj 1).hom.app (Δ 0)) input₀ =
      ULift.up ((1 : Fin 3), false) ∧
    (after.left.app (Δ 0) ≫ (target.obj 1).hom.app (Δ 0)) input₀ =
      ULift.up ((1 : Fin 3), false) := by
  have projection : (target.obj 1).hom.app (Δ 0) = (↾Prod.snd) := by
    change (resolutionAugmented H (F.obj Y)).hom.app (Δ 0) = _
    rw [resolutionAugmented_hom_zero]
    rfl
  rw [projection]
  constructor
  · change (before.left.app (Δ 0) input₀).2 = _
    rw [before₀]
  · change (after.left.app (Δ 0) input₀).2 = _
    rw [after₀]

end BarResolutionTransportReindexTests
