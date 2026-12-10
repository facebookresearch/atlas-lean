/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.TerminationSensitiveNoninterference

/-!
# Tests for termination-sensitive noninterference

Stores have one public and one secret natural-valued variable. The tests exercise both high
branches, a low conditional, an iterating low loop, shared divergence, and the rejection of
a secret-guard loop.

## References

* A. Sabelfeld and A. C. Myers, "Language-based information-flow security",
  *IEEE Journal on Selected Areas in Communications* 21(1):5–19, 2003, Section II
  (low-view noninterference) and Section IV, "Termination channels" (the Volpano–Smith
  restrictions on loops and high conditionals).
-/

public section

namespace CSLibExtTest.ComputerScience.TerminationSensitiveNoninterference

open Cslib.Security.InformationFlow
open Cslib.Security.InformationFlow.TerminationSensitive

private def policy : Bool → Bool := id

private def store (low high : ℕ) : Bool → ℕ := fun x => if x then high else low

private theorem stores_low (low high₁ high₂ : ℕ) :
    LowEquiv policy false (store low high₁) (store low high₂) := by
  intro x hx
  have hxf : x = false := Bool.eq_false_of_le_false hx
  simp [store, hxf]

private def highGuard (σ : Bool → ℕ) : Bool := decide (σ true = 0)

private def lowGuard (σ : Bool → ℕ) : Bool := decide (σ false ≠ 0)

private def highBranch : Command Bool ℕ :=
  .branch highGuard (.assign true fun σ => σ true + 1)
    (.seq (.assign true fun _ => 7) (.assign true fun _ => 9))

private def drain : Command Bool ℕ :=
  .loop lowGuard (.assign false fun σ => σ false - 1)

private def program : Command Bool ℕ := .seq highBranch drain

private theorem highBranch_typed : WellTyped policy false highBranch := by
  refine ⟨true, ?_, ?_, ?_, ?_⟩
  · intro σ₁ σ₂ hσ
    simp only [highGuard, hσ (x := true) (le_refl true)]
  · intro _
    exact ⟨True.intro, True.intro, True.intro⟩
  · refine ⟨le_refl true, ?_⟩
    intro σ₁ σ₂ hσ
    exact congrArg (fun n : ℕ => n + 1) (hσ (x := true) (le_refl true))
  · exact ⟨⟨le_refl true, fun _ _ _ => rfl⟩,
      ⟨le_refl true, fun _ _ _ => rfl⟩⟩

private theorem drain_typed : WellTyped policy false drain := by
  constructor
  · intro σ₁ σ₂ hσ
    simp only [lowGuard, hσ (x := false) (le_refl false)]
  · refine ⟨le_refl false, ?_⟩
    intro σ₁ σ₂ hσ
    exact congrArg (fun n : ℕ => n - 1) (hσ (x := false) (le_refl false))

private theorem program_typed : WellTyped policy false program :=
  ⟨highBranch_typed, drain_typed⟩

private theorem program_run_true : run 5 program (store 2 0) = some (store 0 1) := by
  simp [run, program, highBranch, drain, highGuard, lowGuard, store, Function.update]
  funext x
  cases x <;> rfl

private theorem program_run_false : run 5 program (store 2 5) = some (store 0 9) := by
  simp [run, program, highBranch, drain, highGuard, lowGuard, store, Function.update]
  funext x
  cases x <;> rfl

example : ∃ τ₁ τ₂ : Bool → ℕ,
    Terminates program (store 2 0) τ₁ ∧ Terminates program (store 2 5) τ₂ ∧
      LowEquiv policy false τ₁ τ₂ := by
  rcases termination_sensitive_noninterference policy program program_typed
      (store 2 0) (store 2 5) (stores_low 2 0 5) with hdiv | hterm
  · have hf := hdiv.1 5
    rw [program_run_true] at hf
    contradiction
  · exact hterm

example : Terminates program (store 2 0) (store 0 1) ∧
    Terminates program (store 2 5) (store 0 9) :=
  ⟨⟨5, program_run_true⟩, ⟨5, program_run_false⟩⟩

private def lowBranch : Command Bool ℕ :=
  .branch lowGuard (.assign false fun _ => 0) (.assign false fun _ => 1)

private theorem lowBranch_typed : WellTyped policy false lowBranch := by
  refine ⟨false, ?_, ?_, ?_, ?_⟩
  · intro σ₁ σ₂ hσ
    simp only [lowGuard, hσ (x := false) (le_refl false)]
  · intro h
    contradiction
  · exact ⟨le_refl false, fun _ _ _ => rfl⟩
  · exact ⟨le_refl false, fun _ _ _ => rfl⟩

example (low high₁ high₂ : ℕ) :
    (Diverges lowBranch (store low high₁) ∧ Diverges lowBranch (store low high₂)) ∨
      ∃ τ₁ τ₂ : Bool → ℕ, Terminates lowBranch (store low high₁) τ₁ ∧
        Terminates lowBranch (store low high₂) τ₂ ∧ LowEquiv policy false τ₁ τ₂ :=
  termination_sensitive_noninterference policy lowBranch lowBranch_typed
    (store low high₁) (store low high₂) (stores_low low high₁ high₂)

example : run 2 lowBranch (store 0 4) = some (store 1 4) ∧
    run 2 lowBranch (store 2 4) = some (store 0 4) := by
  constructor <;>
    simp [run, lowBranch, lowGuard, store] <;>
    funext x <;> cases x <;> rfl

example : run 2 highBranch (store 3 5) = none ∧
    Terminates highBranch (store 3 5) (store 3 9) := by
  constructor
  · rfl
  · refine ⟨3, ?_⟩
    simp [run, highBranch, highGuard, store]
    funext x
    cases x <;> rfl

private def forever : Command Bool ℕ := .loop (fun _ => true) highBranch

private theorem forever_typed : WellTyped policy false forever :=
  ⟨fun _ _ _ => rfl, highBranch_typed⟩

private theorem forever_diverges (σ : Bool → ℕ) : Diverges forever σ := by
  intro n
  induction n generalizing σ with
  | zero => rfl
  | succ n ih =>
    change (run n highBranch σ).bind (run n forever) = none
    cases run n highBranch σ with
    | none => rfl
    | some ρ => exact ih ρ

example : Diverges forever (store 3 0) ∧ Diverges forever (store 3 5) := by
  rcases termination_sensitive_noninterference policy forever forever_typed
      (store 3 0) (store 3 5) (stores_low 3 0 5) with hdiv | hterm
  · exact hdiv
  · obtain ⟨τ₁, _, ⟨n, hn⟩, _, _⟩ := hterm
    rw [forever_diverges (store 3 0) n] at hn
    contradiction

private def secretLoop : Command Bool ℕ := .loop highGuard .skip

example : ¬ WellTyped policy false secretLoop := by
  intro ht
  have heq := ht.1 (store 3 0) (store 3 5) (stores_low 3 0 5)
  simp [highGuard, store] at heq

example : ¬ WellTyped policy false (.branch highGuard secretLoop .skip) := by
  rintro ⟨ℓ, hr, hf, _, _⟩
  cases ℓ with
  | false =>
    have heq := hr (store 3 0) (store 3 5) (stores_low 3 0 5)
    simp [highGuard, store] at heq
  | true => exact (hf rfl).1

end CSLibExtTest.ComputerScience.TerminationSensitiveNoninterference
