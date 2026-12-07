/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.BarEMSimplexMapMonoEpi
import Mathlib.CategoryTheory.Monad.Types

/-!
Two last faces and the corresponding degeneracies exhibit a split pair in the pointed `Option`
bar. The face composite identifies a missing innermost value with the chosen point, whereas the
degeneracy composite never produces a missing innermost value with both outer layers present.
-/

noncomputable section

open CategoryTheory CategoryTheory.Monad Opposite
open SimplexCategory (mk δ σ)

namespace BarEMSimplexMapMonoEpiTest

private abbrev O : Monad Type := ofTypeMonad Option
private def pointed : O.Algebra where
  A := Bool
  a := ↾fun x : Option Bool ↦ x.getD true
  unit := by ext x; rfl
  assoc := by ext x; rcases x with _ | (_ | _) <;> rfl

private abbrev i₀ : mk 0 ⟶ mk 1 := δ (Fin.last 1)
private abbrev i₁ : mk 1 ⟶ mk 2 := δ (Fin.last 2)
private abbrev p₁ : mk 2 ⟶ mk 1 := σ (Fin.last 1)
private abbrev p₀ : mk 1 ⟶ mk 0 := σ (Fin.last 0)
private abbrev includeFirst := i₀ ≫ i₁
private abbrev collapseAll := p₁ ≫ p₀
private abbrev bar := (emEvaluatedAugmented pointed).left
private abbrev faces := bar.map includeFirst.op
private abbrev degeneracies := bar.map collapseAll.op

private theorem simplex_split : includeFirst ≫ collapseAll = 𝟙 (mk 0) := by
  change (i₀ ≫ i₁) ≫ (p₁ ≫ p₀) = _
  have h₁ : i₁ ≫ p₁ = 𝟙 (mk 1) := SimplexCategory.δ_comp_σ_succ
  have h₀ : i₀ ≫ p₀ = 𝟙 (mk 0) := SimplexCategory.δ_comp_σ_succ
  rw [Category.assoc, ← Category.assoc i₁ p₁ p₀, h₁, Category.id_comp, h₀]

private theorem bar_split : degeneracies ≫ faces = 𝟙 _ := by
  rw [← bar.map_comp, ← op_comp, simplex_split, op_id, bar.map_id]

private def faceSection : SplitEpi faces := ⟨degeneracies, bar_split⟩
private def degeneracyRetraction : SplitMono degeneracies := ⟨faces, bar_split⟩

private abbrev Double := Option (Option Bool)
private abbrev Triple := Option Double

private theorem lastFaceOne : (bar.map i₀.op).f = (↾fun x : Double ↦ x.map (·.getD true)) := by
  change (emEvalAlgebra.map ((emBar pointed).map i₀.op)).f = _
  rw [emBar_map_δ_op]
  change (barFaceApp (T := O) (R := emRightModule) (L := algebraLeftModule pointed) 0
    (Fin.last 1) ⟨PUnit.unit⟩).f = _
  rw [barFaceApp_of_val_last rfl, algebraLeftModule_action_app, emRightModule_functor_map_f]
  rfl

private theorem lastFaceTwo : (bar.map i₁.op).f =
    (↾fun x : Triple ↦ x.map (Option.map (·.getD true))) := by
  change (emEvalAlgebra.map ((emBar pointed).map i₁.op)).f = _
  rw [emBar_map_δ_op]
  change (barFaceApp (T := O) (R := emRightModule) (L := algebraLeftModule pointed) 1
    (Fin.last 2) ⟨PUnit.unit⟩).f = _
  rw [barFaceApp_of_val_last rfl, algebraLeftModule_action_app, emRightModule_functor_map_f]
  rfl

private theorem faces_read : faces.f =
    (↾fun x : Triple ↦ (x.map (Option.map (·.getD true))).map (·.getD true)) := by
  change (bar.map (i₀ ≫ i₁).op).f = _
  rw [op_comp, bar.map_comp]
  change (bar.map i₁.op).f ≫ (bar.map i₀.op).f = _
  rw [lastFaceTwo, lastFaceOne]
  rfl

private theorem lastDegZero : (bar.map p₀.op).f = (↾fun x : Option Bool ↦ x.map some) := by
  change (emEvalAlgebra.map ((emBar pointed).map p₀.op)).f = _
  rw [emBar_map_σ_op]
  change (((barDegeneracy (T := O) (R := emRightModule) (L := algebraLeftModule pointed)
    0 (Fin.last 0)).app ⟨PUnit.unit⟩).f) = _
  rw [barDegeneracy_app, emRightModule_functor_map_f]
  rfl

private theorem lastDegOne : (bar.map p₁.op).f = (↾fun x : Double ↦ x.map (Option.map some)) := by
  change (emEvalAlgebra.map ((emBar pointed).map p₁.op)).f = _
  rw [emBar_map_σ_op]
  change (((barDegeneracy (T := O) (R := emRightModule) (L := algebraLeftModule pointed)
    1 (Fin.last 1)).app ⟨PUnit.unit⟩).f) = _
  rw [barDegeneracy_app, emRightModule_functor_map_f]
  rfl

private theorem degeneracies_read : degeneracies.f =
    (↾fun x : Option Bool ↦ (x.map some).map (Option.map some)) := by
  change (bar.map (p₁ ≫ p₀).op).f = _
  rw [op_comp, bar.map_comp]
  change (bar.map p₀.op).f ≫ (bar.map p₁.op).f = _
  rw [lastDegZero, lastDegOne]
  rfl

private abbrev missing : Triple := some (some none)
private abbrev atPoint : Triple := some (some (some true))

/-- The face composite has a collision despite having a section in the algebra category. -/
example : missing ≠ atPoint ∧ faces.f missing = some true ∧ faces.f atPoint = some true := by
  rw [faces_read]
  exact ⟨by decide, rfl, rfl⟩

/-- The degeneracy composite has a missing output despite admitting an algebra retraction. -/
private theorem output_missing : ∀ x : Option Bool, degeneracies.f x ≠ missing := by
  rw [degeneracies_read]
  intro x
  cases x with
  | none =>
    change (none : Triple) ≠ missing
    decide
  | some b =>
    change (some (some (some b)) : Triple) ≠ missing
    cases b <;> decide

example : degeneracies.f (some false) = some (some (some false)) ∧ degeneracies.f none = none := by
  rw [degeneracies_read]
  exact ⟨rfl, rfl⟩

private theorem faceNotMono : ¬ Mono faces := by
  intro hm
  let : Mono faces := hm
  let : IsSplitEpi faces := IsSplitEpi.mk' faceSection
  let : IsIso faces := isIso_of_mono_of_isSplitEpi faces
  have hinj := ((isIso_iff_bijective (O.forget.map faces)).mp inferInstance).1
  apply (by decide : missing ≠ atPoint)
  apply hinj
  change faces.f missing = faces.f atPoint
  rw [faces_read]
  rfl

private theorem degeneracyNotEpi : ¬ Epi degeneracies := by
  intro he
  let : Epi degeneracies := he
  let : IsSplitMono degeneracies := IsSplitMono.mk' degeneracyRetraction
  let : IsIso degeneracies := isIso_of_epi_of_isSplitMono degeneracies
  have hsurj := ((isIso_iff_bijective (O.forget.map degeneracies)).mp inferInstance).2
  obtain ⟨x, hx⟩ := hsurj missing
  exact output_missing x hx

example : Epi faces ∧ ¬ Mono faces := ⟨faceSection.epi, faceNotMono⟩
example : Mono degeneracies ∧ ¬ Epi degeneracies := ⟨degeneracyRetraction.mono, degeneracyNotEpi⟩

example : ¬ IsIso pointed.a := by
  intro h
  have hinj := ((isIso_iff_bijective pointed.a).mp h).1
  exact (by decide : (none : Option Bool) ≠ some true) (hinj rfl)

example : Epi faces :=
  (emEvaluatedAugmented_map_epi_iff pointed includeFirst).mpr (Or.inl inferInstance)

example : Mono degeneracies :=
  (emEvaluatedAugmented_map_mono_iff pointed collapseAll).mpr (Or.inl inferInstance)

end BarEMSimplexMapMonoEpiTest
