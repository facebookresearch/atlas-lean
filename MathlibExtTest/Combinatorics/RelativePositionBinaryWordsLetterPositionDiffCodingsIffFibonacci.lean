/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RelativePositionBinaryWordsLetterPositionDiffCodingsIffFibonacci
import MathlibExt.Combinatorics.Words.FibonacciLetterPositions

/-!
# Tests for gap codings of binary words

The Fibonacci word has ordinary and injective codings with both input values determined.
The alternating word has ordinary codings and cannot have injective codings.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 46
(`jis-2025-25.1.5-thm-46`).
-/

namespace MathlibExtTest.Combinatorics

namespace RelativePositionBinaryWordsLetterPositionDiffCodingsIffFibonacci

open MetaMathlibExt

private theorem fibonacci_hypotheses : BothLettersInfinite (fun i => !fibInf i) := by
  constructor
  · intro hf
    have hg := fibonacciWord_letterPosition_diff.1 (hf.toFinset.card + 1) (by omega)
    have hz := Nat.nth_of_card_le (p := fun i => (!fibInf i) = true) hf
      (n := hf.toFinset.card + 1) (by omega)
    simp only [letterPosition, Nat.add_sub_cancel, hz, Nat.zero_sub] at hg
    split at hg <;> omega
  · intro hf
    have hg := fibonacciWord_letterPosition_diff.2.1 (hf.toFinset.card + 1) (by omega)
    have hz := Nat.nth_of_card_le (p := fun i => (!fibInf i) = false) hf
      (n := hf.toFinset.card + 1) (by omega)
    simp only [letterPosition, Nat.add_sub_cancel, hz, Nat.zero_sub] at hg
    split at hg <;> omega

private theorem alternating_hypotheses : BothLettersInfinite (fun i => decide (i % 2 = 0)) := by
  constructor
  · exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n)
      (by intro x y h; change 2 * x = 2 * y at h; omega) (by intro n; simp)
  · exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n + 1)
      (by intro x y h; change 2 * x + 1 = 2 * y + 1 at h; omega)
      (by intro n; simp [Nat.add_mod])

example :
    ∃ σa σb : Bool → ℕ,
      (∀ n, 1 ≤ n →
        letterPosition (fun i => !fibInf i) true (n + 1) -
          letterPosition (fun i => !fibInf i) true n = σa (!fibInf (n - 1)) ∧
        letterPosition (fun i => !fibInf i) false (n + 1) -
          letterPosition (fun i => !fibInf i) false n = σb (!fibInf (n - 1))) ∧
      σa true = 2 ∧ σa false = 1 ∧ σb true = 3 ∧ σb false = 2 := by
  obtain ⟨σa, σb, hσ⟩ :=
    (letterPosition_diff_codings_iff_fibonacci fibonacci_hypotheses (by rfl)).1.mpr (Or.inl rfl)
  refine ⟨σa, σb, hσ, ?_⟩
  have h₁ := hσ 1 (by omega)
  have h₂ := hσ 2 (by omega)
  have hf₀ : fibInf 0 = false := by rfl
  have hf₁ : fibInf 1 = true := by rfl
  rw [fibonacciWord_letterPosition_diff.1 1 (by omega),
    fibonacciWord_letterPosition_diff.2.1 1 (by omega)] at h₁
  rw [fibonacciWord_letterPosition_diff.1 2 (by omega),
    fibonacciWord_letterPosition_diff.2.1 2 (by omega)] at h₂
  simp only [Nat.reduceSub, hf₀, hf₁, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte] at h₁ h₂
  exact ⟨h₁.1.symm, h₂.1.symm, h₁.2.symm, h₂.2.symm⟩

example :
    ∃ σa σb : Bool → ℕ, Function.Injective σa ∧ Function.Injective σb ∧
      ∀ n, 1 ≤ n →
        letterPosition (fun i => !fibInf i) true (n + 1) -
          letterPosition (fun i => !fibInf i) true n = σa (!fibInf (n - 1)) ∧
        letterPosition (fun i => !fibInf i) false (n + 1) -
          letterPosition (fun i => !fibInf i) false n = σb (!fibInf (n - 1)) := by
  exact (letterPosition_diff_codings_iff_fibonacci fibonacci_hypotheses (by rfl)).2.mpr rfl

example :
    ∃ σa σb : Bool → ℕ,
      (∀ n, 1 ≤ n →
        letterPosition (fun i => decide (i % 2 = 0)) true (n + 1) -
          letterPosition (fun i => decide (i % 2 = 0)) true n = σa (decide ((n - 1) % 2 = 0)) ∧
        letterPosition (fun i => decide (i % 2 = 0)) false (n + 1) -
          letterPosition (fun i => decide (i % 2 = 0)) false n = σb (decide ((n - 1) % 2 = 0))) ∧
      σa true = σa false ∧ σb true = σb false := by
  obtain ⟨σa, σb, hσ⟩ :=
    (letterPosition_diff_codings_iff_fibonacci alternating_hypotheses (by decide)).1.mpr
      (Or.inr rfl)
  refine ⟨σa, σb, hσ, ?_⟩
  have hp (α : Bool) (k p : ℕ)
      (hc : Nat.count (fun i => decide (i % 2 = 0) = α) p = k)
      (hl : decide (p % 2 = 0) = α) :
      letterPosition (fun i => decide (i % 2 = 0)) α (k + 1) = p := by
    simpa only [letterPosition, Nat.add_sub_cancel, hc] using
      Nat.nth_count (p := fun i => decide (i % 2 = 0) = α) hl
  have h₁ := hσ 1 (by omega)
  have h₂ := hσ 2 (by omega)
  rw [hp true 1 2 (by decide) (by decide), hp true 0 0 (by decide) (by decide),
    hp false 1 3 (by decide) (by decide), hp false 0 1 (by decide) (by decide)] at h₁
  rw [hp true 2 4 (by decide) (by decide), hp true 1 2 (by decide) (by decide),
    hp false 2 5 (by decide) (by decide), hp false 1 3 (by decide) (by decide)] at h₂
  simp at h₁ h₂
  exact ⟨h₁.1.symm.trans h₂.1, h₁.2.symm.trans h₂.2⟩

example :
    ¬ ∃ σa σb : Bool → ℕ, Function.Injective σa ∧ Function.Injective σb ∧
      ∀ n, 1 ≤ n →
        letterPosition (fun i => decide (i % 2 = 0)) true (n + 1) -
          letterPosition (fun i => decide (i % 2 = 0)) true n = σa (decide ((n - 1) % 2 = 0)) ∧
        letterPosition (fun i => decide (i % 2 = 0)) false (n + 1) -
          letterPosition (fun i => decide (i % 2 = 0)) false n = σb (decide ((n - 1) % 2 = 0)) := by
  intro h
  have he := (letterPosition_diff_codings_iff_fibonacci alternating_hypotheses (by decide)).2.mp h
  have h₂ := congrFun he 3
  change false = true at h₂
  contradiction

example :
    ¬ ∃ σa σb : Bool → ℕ, ∀ n, 1 ≤ n →
      letterPosition (fun i => decide (i % 3 = 0)) true (n + 1) -
        letterPosition (fun i => decide (i % 3 = 0)) true n = σa (decide ((n - 1) % 3 = 0)) ∧
      letterPosition (fun i => decide (i % 3 = 0)) false (n + 1) -
        letterPosition (fun i => decide (i % 3 = 0)) false n = σb (decide ((n - 1) % 3 = 0)) := by
  intro h
  have hw : BothLettersInfinite (fun i => decide (i % 3 = 0)) := by
    constructor
    · exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 3 * n)
        (by intro x y h; change 3 * x = 3 * y at h; omega) (by intro n; simp)
    · exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 3 * n + 1)
        (by intro x y h; change 3 * x + 1 = 3 * y + 1 at h; omega)
        (by intro n; simp [Nat.add_mod])
  rcases (letterPosition_diff_codings_iff_fibonacci hw rfl).1.mp h with he | he
  all_goals
    have h₂ := congrFun he 2
    change false = true at h₂
    contradiction

end RelativePositionBinaryWordsLetterPositionDiffCodingsIffFibonacci

end MathlibExtTest.Combinatorics
