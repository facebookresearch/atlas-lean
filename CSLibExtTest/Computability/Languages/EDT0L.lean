/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.EDT0L

/-! # Tests for finite control and terminal words in EDT0L systems -/

namespace Cslib.Language.EDT0L

open FreeMonoid

-- The empty control path is allowed. The start letter may itself be a terminal.
private def emptyPathControl : RationalControl (Monoid.End (FreeMonoid Bool)) Empty Unit where
  finiteLabels := inferInstance
  finiteStates := inferInstance
  automaton := {
    step := fun _ i => nomatch i
    start := Set.univ
    accept := Set.univ }
  label i := nomatch i

private def terminalStart : System Bool Bool Empty Unit where
  finiteAlphabet := inferInstance
  terminal := Function.Embedding.refl _
  start := true
  control := emptyPathControl
  terminal_output := by
    rintro (_ | i) _
    · exact ⟨[true], rfl⟩
    · exact nomatch i

example : [true] ∈ terminalStart.language := by
  refine ⟨[], ?_, rfl⟩
  apply NFA.accepts_iff_exists_path.mpr
  exact ⟨(), trivial, (), trivial, ⟨.nil ()⟩⟩

example : [] ∉ terminalStart.language := by
  rintro ⟨(_ | i), _, h⟩
  · have hl := congrArg (fun w : FreeMonoid Bool => w.toList.length) h
    exact (by decide : (0 : ℕ) ≠ 1) hl
  · exact nomatch i

-- The empty-path system preserves the Boolean letter involution vacuously on its tables.
private theorem terminalStart_preservesInvolution :
    terminalStart.PreservesInvolution Bool.not Bool.not := by
  refine ⟨Bool.not_not, fun _ => rfl, ?_⟩
  intro i
  exact nomatch i

example : IsInvolutiveEDT0LSubset Bool.not (wordInvolution Bool.not)
    (MonoidHom.id (FreeMonoid Bool)) (terminalStart.interpreted (MonoidHom.id _)) := by
  refine ⟨Function.surjective_id, Bool.not_not, wordInvolution_involutive Bool.not_not,
    fun _ => rfl, Bool, Empty, Unit, terminalStart, Bool.not, ?_,
    terminalStart_preservesInvolution, rfl⟩
  intro i
  exact nomatch i

-- Reversing and complementing a non-palindrome is not just mapping the letters.
example : (wordInvolution Bool.not (ofList [false, false, true])).toList =
    [false, true, true] := rfl

-- Written left-to-right, these labels erase, append false, append true, duplicate.
-- Their composition acts right-to-left on the start letter.
example :
    (copySystem.control.value [.inr false, .inl false, .inl true, .inr true]
      (of (.inr false))).toList = [.inl false, .inl true, .inl false, .inl true] := rfl

example : [] ∈ copySystem.language :=
  (mem_copySystem_language_iff []).mpr ⟨[], rfl⟩

example : [false, true, false, true] ∈ copySystem.language :=
  (mem_copySystem_language_iff _).mpr ⟨[false, true], rfl⟩

-- Two blocks of the same length need not be two copies of the same word.
example : [false, true, true, false] ∉ copySystem.language := by
  intro h
  obtain ⟨v, hv⟩ := (mem_copySystem_language_iff _).mp h
  have hlen := congrArg List.length hv
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have h2 : v.length = 2 := by omega
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp h2
  cases a <;> cases b <;> cases hv

end Cslib.Language.EDT0L
