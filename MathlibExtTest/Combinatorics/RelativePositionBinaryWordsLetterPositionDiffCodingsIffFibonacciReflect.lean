/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RelativePositionBinaryWordsLetterPositionDiffCodingsIffFibonacciReflect

/-!
# Tests for reflected Fibonacci gap codings

Assuming both letters occur infinitely often, the reflected Fibonacci word admits injective
codings, whereas the alternating word admits ordinary codings and excludes injective codings.
Among such coded words starting with b, a word whose fourth letter is b must be the reflected
Fibonacci word.

Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5
(arXiv:2410.12173, TeX source read for the definitions).
-/

namespace MathlibExtTest.Combinatorics
namespace RelativePositionBinaryWordsLetterPositionDiffCodingsIffFibonacciReflect

open MetaMathlibExt

example (hw : BothLettersInfinite fibInf) :
    ∃ σa σb : Bool → ℕ, Function.Injective σa ∧ Function.Injective σb ∧
      ∀ n, 1 ≤ n →
        letterPosition fibInf true (n + 1) - letterPosition fibInf true n =
          σa (fibInf (n - 1)) ∧
        letterPosition fibInf false (n + 1) - letterPosition fibInf false n =
          σb (fibInf (n - 1)) :=
  (letterPosition_diff_codings_iff_fibonacci_reflect hw (by decide)).2.mpr rfl

example (hw : BothLettersInfinite (fun i => decide (i % 2 = 1))) :
    ∃ σa σb : Bool → ℕ, ∀ n, 1 ≤ n →
      letterPosition (fun i => decide (i % 2 = 1)) true (n + 1) -
        letterPosition (fun i => decide (i % 2 = 1)) true n = σa (decide ((n - 1) % 2 = 1)) ∧
      letterPosition (fun i => decide (i % 2 = 1)) false (n + 1) -
        letterPosition (fun i => decide (i % 2 = 1)) false n = σb (decide ((n - 1) % 2 = 1)) :=
  (letterPosition_diff_codings_iff_fibonacci_reflect hw (by decide)).1.mpr (Or.inr rfl)

example (hw : BothLettersInfinite (fun i => decide (i % 2 = 1))) :
    ¬ ∃ σa σb : Bool → ℕ, Function.Injective σa ∧ Function.Injective σb ∧
      ∀ n, 1 ≤ n →
        letterPosition (fun i => decide (i % 2 = 1)) true (n + 1) -
          letterPosition (fun i => decide (i % 2 = 1)) true n =
            σa (decide ((n - 1) % 2 = 1)) ∧
        letterPosition (fun i => decide (i % 2 = 1)) false (n + 1) -
          letterPosition (fun i => decide (i % 2 = 1)) false n =
            σb (decide ((n - 1) % 2 = 1)) := by
  intro h
  have he := (letterPosition_diff_codings_iff_fibonacci_reflect hw (by decide)).2.mp h
  have hb : (fun i => decide (i % 2 = 1)) 3 ≠ fibInf 3 := by decide
  exact hb (congrFun he 3)

example {w : ℕ → Bool} (hw : BothLettersInfinite w) (h₀ : w 0 = false)
    (h₃ : w 3 = false)
    (hc : ∃ σa σb : Bool → ℕ, ∀ n, 1 ≤ n →
      letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
      letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1))) :
    w = fibInf := by
  rcases (letterPosition_diff_codings_iff_fibonacci_reflect hw h₀).1.mp hc with hf | ha
  · exact hf
  · have hh : w 3 = true := by rw [ha]; decide
    rw [h₃] at hh
    cases hh

end RelativePositionBinaryWordsLetterPositionDiffCodingsIffFibonacciReflect
end MathlibExtTest.Combinatorics
