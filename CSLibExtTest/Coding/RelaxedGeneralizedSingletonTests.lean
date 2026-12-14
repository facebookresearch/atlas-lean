/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.RelaxedGeneralizedSingleton

/-! # Tests for the relaxed generalized Singleton bound

The radius has three parameters that are easy to transpose, so the tests fix its value where
the three would differ, pin the two edges of the list-size range, check that a code can fail
the bound at its own rate, and check the bridge to list decoding on codes small enough to
decide, including the two degenerate cases the bridge covers.
-/

open Finset Cslib.CodingTheory MathlibExt.Combinatorics.Coding.ListDecoding
open Cslib.CodingTheory.RelaxedGeneralizedSingleton

namespace CSLibExtTest.Coding.RelaxedGeneralizedSingletonTests

/-! ### The radius -/

/-- At `s = 4`, `L = 2` and `R = 1/2`, the radius is `(2/3)(1 - 2/3) = 2/9`. Transposing `s`
and `L` would give a different value, as would dropping the `+1` in `s - L + 1`. -/
private example : relaxedGeneralizedSingletonRadius (1 / 2) 4 2 = 2 / 9 := by
  unfold relaxedGeneralizedSingletonRadius
  norm_num

/-- With `L = 1` the radius is half of `1 - R`, the ordinary Singleton radius for unique
decoding. -/
private example (s : ℕ) (hs : 0 < s) (R : ℝ) :
    relaxedGeneralizedSingletonRadius R s 1 = (1 - R) / 2 := by
  have hs' : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs.ne'
  have hden : (s : ℝ) - ((1 : ℕ) : ℝ) + 1 = (s : ℝ) := by push_cast; ring
  unfold relaxedGeneralizedSingletonRadius
  rw [hden, mul_comm (s : ℝ) R, mul_div_assoc, div_self hs', mul_one]
  push_cast
  ring

/-- With `L = s` the denominator is `1`, so the radius is `(s/(s+1))(1 - sR)`: this is the
case in which the relaxed bound is furthest from the generalized Singleton radius. -/
private example (s : ℕ) (R : ℝ) :
    relaxedGeneralizedSingletonRadius R s s = ((s : ℝ) / (s + 1)) * (1 - s * R) := by
  unfold relaxedGeneralizedSingletonRadius
  norm_num

/-- A rate of zero gives the generalized Singleton radius at every folding parameter. -/
private example (s L : ℕ) : relaxedGeneralizedSingletonRadius 0 s L = ((L : ℝ) / (L + 1)) := by
  unfold relaxedGeneralizedSingletonRadius
  simp

/-! ### Attaining the bound -/

/-- The predicate requires the list size to be between one and the folding parameter, so a
list size of zero never attains the bound. -/
private example {F : Type} [Fintype F] [DecidableEq F] {n s : ℕ}
    (C : Finset (Fin n → Fin s → F)) : ¬ AttainsRelaxedGeneralizedSingletonBound C 0 := by
  rintro ⟨h, -, -⟩
  exact absurd h (by norm_num)

/-- And neither does a list size above the folding parameter. -/
private example {F : Type} [Fintype F] [DecidableEq F] {n : ℕ}
    (C : Finset (Fin n → Fin 2 → F)) : ¬ AttainsRelaxedGeneralizedSingletonBound C 3 := by
  rintro ⟨-, h, -⟩
  exact absurd h (by norm_num)

/-- The rate is the code's own, so a code can fail the bound: the two words `0000` and `1000`
over one unfolded bit have rate `1/4`, and the radius of that rate admits an error that puts
both of them in one ball. -/
private def twoWords : Finset (Fin 4 → Fin 1 → Bool) :=
  {fun _ _ => false, fun i _ => decide (i = 0)}

private theorem card_twoWords : twoWords.card = 2 := by decide

private theorem rate_twoWords : foldedRate twoWords = 1 / 4 := by
  have hcard : (Fintype.card (Fin 1 → Bool) : ℝ) = 2 := by simp
  rw [foldedRate, card_twoWords, hcard]
  norm_num [Real.logb_self_eq_one]

private example : ¬ AttainsRelaxedGeneralizedSingletonBound twoWords 1 := by
  rintro ⟨-, -, hdec⟩
  have hradius :
      ⌊relaxedGeneralizedSingletonRadius (foldedRate twoWords) 1 1 * ((4 : ℕ) : ℝ)⌋₊ = 1 := by
    rw [rate_twoWords, relaxedGeneralizedSingletonRadius]
    norm_num
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Nat.floor_eq_iff (by norm_num)]
    norm_num
  rw [hradius] at hdec
  have h := hdec (fun _ _ => false)
  revert h
  decide

/-! ### List recovery with one symbol per list -/

/-- On the code of all words of length one over a two-symbol alphabet, list recovery at radius
zero with one symbol per list holds with list size one. -/
private example : IsListRecoverable (univ : Finset (Fin 1 → Bool)) ((0 : ℕ) / (1 : ℕ) : ℝ) 1 1 := by
  rw [isListRecoverable_one_iff_isListDecodable]
  intro y
  refine card_le_one.2 fun a ha b hb => ?_
  simp only [mem_filter, Nat.le_zero, hammingDist_eq_zero] at ha hb
  exact ha.2.symm.trans hb.2

/-- The same code is not list recoverable with list size zero: the received word is itself a
codeword. -/
private example :
    ¬ IsListRecoverable (univ : Finset (Fin 1 → Bool)) ((0 : ℕ) / (1 : ℕ) : ℝ) 1 0 := by
  rw [isListRecoverable_one_iff_isListDecodable]
  intro h
  have hcard := h (fun _ => true)
  rw [Nat.le_zero, card_eq_zero] at hcard
  have : (fun _ => true) ∈ (univ : Finset (Fin 1 → Bool)).filter
      fun c => hammingDist (fun _ => true) c ≤ 0 := by simp
  simp_all

/-- At length zero the bridge still holds, both sides saying the code has at most `L` words. -/
private example {e L : ℕ} (C : Finset (Fin 0 → Bool)) :
    IsListRecoverable C ((e : ℝ) / ((0 : ℕ) : ℝ)) 1 L ↔ IsListDecodable C e L :=
  isListRecoverable_one_iff_isListDecodable C

/-- And over an empty alphabet, where the only code of positive length is empty. -/
private example {n e L : ℕ} (C : Finset (Fin n → Empty)) :
    IsListRecoverable C ((e : ℝ) / n) 1 L ↔ IsListDecodable C e L :=
  isListRecoverable_one_iff_isListDecodable C

end CSLibExtTest.Coding.RelaxedGeneralizedSingletonTests
