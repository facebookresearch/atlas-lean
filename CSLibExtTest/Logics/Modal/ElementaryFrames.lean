/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ElementaryFrames
import Mathlib.Data.Fintype.Order

open FirstOrder FirstOrder.Language

namespace Cslib.Modal.ElementaryFrames.Test

private def reflexive : frameLanguage.Sentence :=
  (BoundedFormula.rel FrameRelations.relR ![.var (.inr 0), .var (.inr 0)]).all

private def loop : KripkeModel Unit Unit := ⟨⟨()⟩, fun _ _ ↦ True, fun _ _ ↦ True⟩

private def noLoop : KripkeModel Unit Unit := ⟨⟨()⟩, fun _ _ ↦ False, fun _ _ ↦ True⟩

private theorem loop_models : FrameModels loop reflexive := fun _ ↦ trivial

example : ¬ FrameModels noLoop reflexive := fun h ↦ h ()

private def p : Cslib.Modal.Formula Unit := .atom ()

example : GlobalSatisfiable reflexive p := ⟨Unit, loop, loop_models, fun _ ↦ trivial⟩

example : ({globalSentence reflexive p} : (modalLanguage Unit).Theory).IsSatisfiable :=
  (globalSatisfiable_iff reflexive p).mp ⟨Unit, loop, loop_models, fun _ ↦ trivial⟩

-- The finite reduction accepts a bundled first-order model of the translated sentence.
example : FiniteGlobalSatisfiable reflexive p := by
  apply (finiteGlobalSatisfiable_iff reflexive p).mpr
  let _ := kripkeStructure loop
  let _ := loop.nonempty_world
  have h : Unit ⊨ ({globalSentence reflexive p} : (modalLanguage Unit).Theory) := by
    rw [Theory.model_singleton_iff]
    exact (realize_globalSentence loop reflexive p).mpr ⟨loop_models, fun _ ↦ trivial⟩
  exact ⟨h.bundled, inferInstanceAs (Finite Unit)⟩

-- The frame condition cannot be discarded even when the modal formula is true everywhere.
example : ¬ @Sentence.Realize (modalLanguage Unit) Unit (kripkeStructure noLoop)
    (globalSentence reflexive p) :=
  fun h ↦ ((realize_globalSentence noLoop reflexive p).mp h).1 ()

private def twoWorlds : KripkeModel Bool Unit :=
  ⟨⟨false⟩, fun s t ↦ s = t, fun s _ ↦ s = false⟩

example : twoWorlds.Satisfies false p := rfl

-- A formula that holds at a point of a reflexive frame need not hold globally on that frame.
example : ¬ @Sentence.Realize (modalLanguage Unit) Bool (kripkeStructure twoWorlds)
    (globalSentence reflexive p) :=
  fun h ↦ Bool.noConfusion (((realize_globalSentence twoWorlds reflexive p).mp h).2 true)

example : ¬ GlobalSatisfiable (⊥ : frameLanguage.Sentence) p := by
  rintro ⟨_, _, h, _⟩
  exact h

-- Kripke carriers cannot be empty: global falsum never has even a finite witness.
example : ¬ FiniteGlobalSatisfiable (⊤ : frameLanguage.Sentence)
    (.bot : Cslib.Modal.Formula Unit) := by
  rintro ⟨_, M, _, _, h⟩
  obtain ⟨w⟩ := M.nonempty_world
  exact h w

private def frameRel {n : ℕ} (x y : Fin n) : frameLanguage.BoundedFormula Empty n :=
  .rel FrameRelations.relR ![.var (.inr x), .var (.inr y)]

-- A transitive, irreflexive frame with a strict common successor for every pair is infinite.
private def directedIrreflexive : frameLanguage.Sentence :=
  (frameRel (n := 1) 0 0).not.all ⊓
    (((frameRel (n := 3) 0 1 ⊓ frameRel 1 2).imp (frameRel 0 2)).all.all.all ⊓
      (frameRel (n := 3) 0 2 ⊓ frameRel 1 2).ex.all.all)

private theorem directedIrreflexive_iff {W : Type} (M : KripkeModel W Unit) :
    FrameModels M directedIrreflexive ↔ (∀ w, ¬ M.rel w w) ∧
      (∀ x y z, M.rel x y ∧ M.rel y z → M.rel x z) ∧ Directed M.rel id := by
  let _ := frameStructure M.rel
  change BoundedFormula.Realize directedIrreflexive (default : Empty → W) default ↔ _
  simp only [directedIrreflexive, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_not, BoundedFormula.realize_inf, BoundedFormula.realize_imp]
  rfl

private def natFrame : KripkeModel ℕ Unit := ⟨⟨0⟩, (· < ·), fun _ _ ↦ True⟩

private abbrev truth : Cslib.Modal.Formula Unit := Cslib.Modal.Formula.top

example : GlobalSatisfiable directedIrreflexive truth := by
  refine ⟨ℕ, natFrame, (directedIrreflexive_iff natFrame).mpr ⟨lt_irrefl, ?_, ?_⟩,
    natFrame.satisfies_top⟩
  · intro _ _ _ h
    exact lt_trans h.1 h.2
  · intro x y
    exact ⟨max x y + 1, Nat.lt_succ_of_le (le_max_left _ _), Nat.lt_succ_of_le (le_max_right _ _)⟩

example : ¬ FiniteGlobalSatisfiable directedIrreflexive truth := by
  rintro ⟨W, M, hfinite, hframe, _⟩
  let _ := M.nonempty_world
  let _ := hfinite
  obtain ⟨hirr, htrans, hdir⟩ := (directedIrreflexive_iff M).mp hframe
  let _ : IsTrans W M.rel := ⟨fun x y z hxy hyz ↦ htrans x y z ⟨hxy, hyz⟩⟩
  obtain ⟨z, hz⟩ := Directed.finite_le hdir (id : W → W)
  exact hirr z (hz z)

end Cslib.Modal.ElementaryFrames.Test
