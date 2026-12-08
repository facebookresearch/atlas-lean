/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.RelevantLambek

open Cslib.RelevantLambek

variable {Atom : Type*} (A B : Formula Atom)

-- The right- and left-division introductions may discharge the only hypothesis.
example : Derivable [] (.over A A) := .overR (.ax A)
example : Derivable [] (.under A A) := .underR (.ax A)

-- Residual application consumes its argument on the appropriate side.
example : Derivable [.over B A, A] B := Derivable.overL (Δ₁ := []) (Δ₂ := []) (.ax A) (.ax B)
example : Derivable [A, .under A B] B := Derivable.underL (Δ₁ := []) (Δ₂ := []) (.ax A) (.ax B)

-- A marked hypothesis may cross an unmarked one.
example : Derivable [.bang A, .over B A] B := by
  apply Derivable.permLeft (Δ₁ := []) (Δ₂ := []) (Γ := [.over B A])
  apply Derivable.derelict (Γ₁ := [.over B A]) (Γ₂ := [])
  exact Derivable.overL (Δ₁ := []) (Δ₂ := []) (.ax A) (.ax B)

-- When every formula is an atom with zero or more markings, a derivation cannot discard
-- an assumption with a different atom. Divisions cannot occur in such a cut-free derivation.
private def leaf {α : Type*} : Formula α → Option α
  | .atom a => some a
  | .bang A => leaf A
  | _ => none

private theorem sameLeaf {α : Type*} {Γ : List (Formula α)} {B : Formula α} (d : Derivable Γ B)
    (a : α) (hΓ : ∀ F ∈ Γ, (leaf F).isSome = true) (hB : leaf B = some a) :
    ∀ F ∈ Γ, leaf F = some a := by
  induction d with
  | ax => simpa using hB
  | @overL Γ Δ₁ Δ₂ A B C _ _ _ _ =>
    have hn := hΓ (.over B A) (by simp)
    cases hn
  | @underL Γ Δ₁ Δ₂ A B C _ _ _ _ =>
    have hn := hΓ (.under A B) (by simp)
    cases hn
  | overR => cases hB
  | underR => cases hB
  | promote _ ih => exact ih hΓ hB
  | derelict _ ih =>
    simp only [List.forall_mem_append, List.forall_mem_cons, leaf] at *
    exact ih hΓ hB
  | permLeft _ ih | permRight _ ih | contract _ ih =>
    simp only [List.forall_mem_append, List.forall_mem_cons, leaf] at *
    grind

-- In particular, the marked assumption cannot simply be weakened away.
example : ¬ Derivable [.bang (.atom true), .atom false] (.atom false) := by
  intro d
  have h := sameLeaf d false (by simp [leaf]) rfl (.bang (.atom true)) (by simp)
  contradiction

-- Promotion also applies when there are no hypotheses at all.
example : Derivable [] (.bang (.over A A)) := Derivable.promote (Γ := []) (.overR (.ax A))
