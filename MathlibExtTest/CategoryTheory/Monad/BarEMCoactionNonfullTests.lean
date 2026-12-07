/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monad.BarEMCoactionNonfull
import Mathlib.CategoryTheory.Monad.Types

/-! The proper pointed `Option` coaction splits the original bar augmentation,
but the retraction onto its image is not an evaluated algebra-bar map. -/

noncomputable section

open CategoryTheory CategoryTheory.Monad Opposite SimplicialObject.Augmented Limits

namespace BarEMCoactionNonfullTest

private abbrev O : Monad Type := ofTypeMonad Option

private def pointed : O.Algebra where
  A := Bool
  a := ↾fun x : Option Bool ↦ x.getD true
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

private def mark (x : Bool) : Option Bool := if x then none else some false

private def coaction : pointed ⟶ O.free.obj pointed.A where
  f := ↾mark
  h := by
    ext x
    cases x with
    | none => rfl
    | some x => cases x <;> rfl

private def coalgebra : O.adj.toComonad.Coalgebra where
  A := pointed
  a := coaction
  counit := by ext x; cases x <;> rfl
  coassoc := by ext x; cases x <;> rfl

private abbrev X := emEvaluatedAugmented coalgebra.A
private abbrev sectionMap := emEvaluatedCoactionSection coalgebra
private abbrev endo := emEvaluatedCoactionEndo coalgebra
private abbrev s₀ := op (SimplexCategory.mk 0)
private abbrev s₁ := op (SimplexCategory.mk 1)
private abbrev eps : O.free.obj pointed.A ⟶ pointed := X.hom.app s₀
private abbrev sectionAtZero : pointed ⟶ O.free.obj pointed.A := sectionMap.left.app s₀

private theorem augmentation_read : eps.f = pointed.a :=
  (whiskeringObj_obj_hom_app_mk O.forget X 0).symm.trans (emLiteralAugmented_hom_zero pointed)

private theorem degreeZeroSectionRead : sectionAtZero.f = ↾mark := by
  let init := SimplexCategory.isTerminalZero.op
  have h : init.to s₀ = 𝟙 s₀ := init.hom_ext _ _
  have hd : X.left.map (𝟙 s₀) = 𝟙 (O.free.obj pointed.A) := X.left.map_id s₀
  have hpath : sectionAtZero = coaction := by
    change (emEvaluatedCoactionRightExtraDegeneracy coalgebra).s' ≫ X.left.map (init.to s₀) = _
    rw [h, hd, emEvaluatedCoactionRightExtraDegeneracy_s']
    exact Category.comp_id _
  exact congrArg Algebra.Hom.f hpath

private theorem degreeOneSectionRead : (sectionMap.left.app s₁).f =
    (↾fun x : Bool ↦ (mark x).map some) := by
  let init := SimplexCategory.isTerminalZero.op
  have h : init.to s₁ = (SimplexCategory.σ (0 : Fin 1)).op := init.hom_ext _ _
  change ((emEvaluatedCoactionRightExtraDegeneracy coalgebra).s' ≫
    emEvalAlgebra.map ((emBar pointed).map (init.to s₁))).f = _
  rw [h, emBar_map_σ_op, emEvaluatedCoactionRightExtraDegeneracy_s']
  rfl

example : (sectionMap.left.app s₀).f true = none ∧
    (sectionMap.left.app s₀).f false = some false := by
  rw [degreeZeroSectionRead]
  exact ⟨rfl, rfl⟩

example : (sectionMap.left.app s₁).f true = none ∧
    (sectionMap.left.app s₁).f false = some (some false) := by
  rw [degreeOneSectionRead]
  exact ⟨rfl, rfl⟩

private theorem degreeZeroEndoRead : (endo.left.app s₀).f =
    (↾fun x : Option Bool ↦ mark (x.getD true)) := by
  change (eps ≫ sectionAtZero).f = _
  rw [Algebra.comp_f, augmentation_read, degreeZeroSectionRead]
  rfl

example : endo.right = 𝟙 pointed := by change 𝟙 pointed ≫ 𝟙 pointed = _; simp

example : (endo.left.app s₀).f (some true) = none ∧
    (endo.left.app s₀).f (some false) = some false ∧
    (endo.left.app s₀).f none = none := by
  rw [degreeZeroEndoRead]
  exact ⟨rfl, rfl, rfl⟩

example : endo ≠ 𝟙 X := by
  intro h
  have h₀ := congrArg (fun m : X ⟶ X ↦ (m.left.app s₀).f (some true)) h
  rw [degreeZeroEndoRead] at h₀
  change (none : Option Bool) = some true at h₀
  cases h₀

example (f : pointed ⟶ pointed) : endo ≠
    (SimplicialObject.Augmented.whiskeringObj _ _ emEvalAlgebra).map (emHom f) := by
  intro h
  have ha := congrArg (fun m : X ⟶ X ↦ m.right) h
  change 𝟙 pointed ≫ 𝟙 pointed = emEvalAlgebra.map (emHom f).right at ha
  rw [Category.id_comp, emHom_right] at ha
  have hf : f = 𝟙 pointed := ha.symm
  subst f
  rw [emHom_id] at h
  have hi : (SimplicialObject.Augmented.whiskeringObj _ _ emEvalAlgebra).map
      (𝟙 (emAugmented pointed)) = 𝟙 X := CategoryTheory.Functor.map_id _ _
  have h₀ := congrArg (fun m : X ⟶ X ↦ (m.left.app s₀).f (some true)) (h.trans hi)
  rw [degreeZeroEndoRead] at h₀
  change (none : Option Bool) = some true at h₀
  cases h₀

private theorem augmentation_not_mono : ¬ Mono eps := by
  intro h
  let : Mono eps := h
  have hs : sectionAtZero ≫ eps = 𝟙 pointed := by
    apply Algebra.Hom.ext
    rw [Algebra.comp_f, augmentation_read, degreeZeroSectionRead]
    exact ConcreteCategory.hom_ext _ _ fun x : Bool ↦ by cases x <;> rfl
  have hmono : eps ≫ sectionAtZero = 𝟙 _ := by
    apply (cancel_mono eps).mp
    rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
  have hz := congrArg (fun f : X.left.obj s₀ ⟶ X.left.obj s₀ ↦ f.f (some true)) hmono
  change (endo.left.app s₀).f (some true) = some true at hz
  rw [degreeZeroEndoRead] at hz
  change (none : Option Bool) = some true at hz
  cases hz

example (f : pointed ⟶ pointed) : endo ≠
    (SimplicialObject.Augmented.whiskeringObj _ _ emEvalAlgebra).map (emHom f) :=
  emEvaluatedCoactionEndo_not_emHom coalgebra augmentation_not_mono f

end BarEMCoactionNonfullTest
