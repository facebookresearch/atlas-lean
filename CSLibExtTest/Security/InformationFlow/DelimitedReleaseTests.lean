/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.InformationFlow.DelimitedRelease

/-!
# Tests for delimited release

Check that marking a dead branch changes the hatch policy without changing execution, and that
release compares initial hatch values and only compares final values when both runs terminate.
-/

namespace Cslib.Security.InformationFlow.Tests

open Cslib.IMP

private def policy (x : Nat) : Bool := decide (x ≠ 0)

private theorem visible_iff (x : Nat) : policy x ≤ false ↔ x = 0 := by
  constructor
  · intro hx
    simpa [policy] using Bool.eq_false_of_le_false hx
  · rintro rfl
    decide

private def secretSquare : AExp := .mul (.var 1) (.var 1)

private def squareProgram : Cmd :=
  .ite (.truth true) (.assign 0 secretSquare) (.assign 0 secretSquare)

-- `if true then l := h * h else l := declassify(h * h)`.
private def squareMarked : DeclassCmd :=
  ⟨squareProgram, [⟨.inl secretSquare, .iteElse (.assign .here)⟩]⟩

private def squareUnmarked : DeclassCmd := ⟨squareProgram, []⟩

private theorem squareMarked_hatches : squareMarked.escapeHatches = [.inl secretSquare] := by
  simp [squareMarked]

private theorem squareMarked_erase : squareMarked.erase = squareProgram := by
  rw [squareMarked, DeclassCmd.erase_mk]

private theorem squareUnmarked_hatches : squareUnmarked.escapeHatches = [] := by
  simp [squareUnmarked]

private theorem squareUnmarked_erase : squareUnmarked.erase = squareProgram := by
  rw [squareUnmarked, DeclassCmd.erase_mk]

example : squareMarked.erase = squareUnmarked.erase :=
  squareMarked_erase.trans squareUnmarked_erase.symm

-- An expression that is not in the command cannot be named as an escape hatch.
example : IsEmpty (Cmd.ReleaseSite (.assign 0 (.var 1)) (.inl (.add (.var 1) (.const 0)))) := by
  refine ⟨fun h => ?_⟩
  cases h with
  | assign site => cases site

-- A guard and a proper arithmetic subexpression both contribute when marked.
example :
    (DeclassCmd.mk squareProgram [⟨.inr (.truth true), .iteGuard .here⟩,
      ⟨.inl (.var 1), .iteElse (.assign (.mulLeft .here))⟩]).escapeHatches =
      [.inr (.truth true), .inl (.var 1)] := by
  simp

private theorem square_runs_iff {s t : Nat → Nat} :
    BigStep squareProgram s t ↔ t = Function.update s 0 (s 1 * s 1) := by
  simp [squareProgram, BigStep.ite_iff, secretSquare]

-- Compute the visible output directly for all terminating pairs agreeing on the hatch.
private theorem square_release : DelimitedRelease policy false squareMarked := by
  rw [delimitedRelease_iff, squareMarked_hatches, squareMarked_erase]
  intro s t s' t' _ hagree hs ht x hx
  have hvalue : s 1 * s 1 = t 1 * t 1 := by
    simpa [secretSquare] using hagree (.inl secretSquare) (List.mem_singleton_self _)
  rw [square_runs_iff.mp hs, square_runs_iff.mp ht, (visible_iff x).mp hx]
  simpa using hvalue

private def input (secret : Nat) (x : Nat) : Nat := if x = 1 then secret else 0

private theorem inputs_lowEquiv (a b : Nat) : LowEquiv policy false (input a) (input b) := by
  apply lowEquiv_iff.mpr
  intro x hx
  simp [(visible_iff x).mp hx, input]

-- Without the mark, the two inputs agree publicly but the public outputs are 4 and 9.
example : ¬ DelimitedRelease policy false squareUnmarked := by
  rw [delimitedRelease_nil_iff squareUnmarked_hatches, squareUnmarked_erase]
  intro h
  have hs : BigStep squareProgram (input 2) (Function.update (input 2) 0 4) :=
    square_runs_iff.mpr rfl
  have ht : BigStep squareProgram (input 3) (Function.update (input 3) 0 9) :=
    square_runs_iff.mpr rfl
  have hbad : (4 : Nat) = 9 := by
    simpa using lowEquiv_iff.mp (h (inputs_lowEquiv 2 3) hs ht) 0 ((visible_iff 0).mpr rfl)
  exact (by decide : (4 : Nat) ≠ 9) hbad

-- Hatch values are taken before the command: erasing the secret afterwards is allowed.
private def eraseAfterRelease : Cmd := .seq squareProgram (.assign 1 (.const 0))

private def eraseAfterMarked : DeclassCmd :=
  ⟨eraseAfterRelease, [⟨.inl (.const 0), .seqRight (.assign .here)⟩,
    ⟨.inl secretSquare, .seqLeft (.iteElse (.assign .here))⟩]⟩

private theorem erase_runs_iff {s t : Nat → Nat} :
    BigStep eraseAfterRelease s t ↔
      t = Function.update (Function.update s 0 (s 1 * s 1)) 1 0 := by
  simp [eraseAfterRelease, BigStep.seq_iff, square_runs_iff]

example : DelimitedRelease policy false eraseAfterMarked := by
  have hh : eraseAfterMarked.escapeHatches = [.inl (.const 0), .inl secretSquare] := by
    simp [eraseAfterMarked]
  have he : eraseAfterMarked.erase = eraseAfterRelease := by
    rw [eraseAfterMarked, DeclassCmd.erase_mk]
  rw [delimitedRelease_iff, hh, he]
  intro s t s' t' _ hagree hs ht x hx
  have hvalue : s 1 * s 1 = t 1 * t 1 := by
    simpa [secretSquare] using hagree (.inl secretSquare) (by simp)
  rw [erase_runs_iff.mp hs, erase_runs_iff.mp ht, (visible_iff x).mp hx]
  simpa [Function.update_of_ne (by decide : (0 : Nat) ≠ 1)] using hvalue

private def isZero : BExp := .eq (.var 1) (.const 0)

private def branchOnSecret : Cmd := .ite isZero (.assign 0 (.const 4)) (.assign 0 (.const 9))

private theorem branch_runs_iff {s t : Nat → Nat} :
    BigStep branchOnSecret s t ↔ t = Function.update s 0 (if isZero.eval s then 4 else 9) := by
  cases h : isZero.eval s <;> simp [branchOnSecret, BigStep.ite_iff, h]

-- Agreement on the marked Boolean guard suffices to equate the two visible outputs.
example : DelimitedRelease policy false ⟨branchOnSecret, [⟨.inr isZero, .iteGuard .here⟩]⟩ := by
  rw [delimitedRelease_iff, DeclassCmd.erase_mk, DeclassCmd.escapeHatches_mk]
  simp only [List.map_cons, List.map_nil]
  intro s t s' t' _ hagree hs ht x hx
  have hg : isZero.eval s = isZero.eval t := hagree (.inr isZero) (List.mem_singleton_self _)
  rw [branch_runs_iff.mp hs, branch_runs_iff.mp ht, (visible_iff x).mp hx, hg]
  simp

private theorem loop_does_not_terminate {s t : Nat → Nat} :
    ¬ BigStep (.while (.truth true) .skip) s t := by
  intro h
  generalize hc : Cmd.while (.truth true) .skip = c at h
  induction h with
  | whileFalse hg =>
    cases hc
    simp at hg
  | whileTrue _ _ _ _ ih => exact ih hc
  | _ => cases hc

private def partialProgram : Cmd :=
  .ite (.eq (.var 1) (.const 0)) .skip (.while (.truth true) .skip)

private theorem partial_runs_iff {s t : Nat → Nat} :
    BigStep partialProgram s t ↔ s 1 = 0 ∧ t = s := by
  simp [partialProgram, BigStep.ite_iff, loop_does_not_terminate]

-- Both terminating runs preserve their inputs, so no hatch is needed.
example : DelimitedRelease policy false ⟨partialProgram, []⟩ := by
  rw [delimitedRelease_nil_iff (by simp), DeclassCmd.erase_mk]
  intro s t s' t' hst hs ht
  rwa [(partial_runs_iff.mp hs).2, (partial_runs_iff.mp ht).2]

-- Yet the secret can determine whether the program terminates.
example : LowEquiv policy false (input 0) (input 1) ∧
    BigStep partialProgram (input 0) (input 0) ∧ ¬ ∃ t, BigStep partialProgram (input 1) t := by
  refine ⟨inputs_lowEquiv 0 1, partial_runs_iff.mpr ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨t, ht⟩
  have h := (partial_runs_iff.mp ht).1
  simp [input] at h

-- Client: use release to get equality at the public variable of the two final states.
example {s' t' : Nat → Nat} (hs : BigStep squareProgram (input 2) s')
    (ht : BigStep squareProgram (input 2) t') : s' 0 = t' 0 := by
  have useRelease := delimitedRelease_iff.mp square_release
  rw [squareMarked_hatches, squareMarked_erase] at useRelease
  exact useRelease (inputs_lowEquiv 2 2) (by intro e _; cases e <;> rfl) hs ht 0
    ((visible_iff 0).mpr rfl)

end Cslib.Security.InformationFlow.Tests
