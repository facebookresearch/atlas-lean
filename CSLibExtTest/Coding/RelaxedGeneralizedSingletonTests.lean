/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.RelaxedGeneralizedSingleton

/-! # Tests for the relaxed generalized Singleton bound

The radius has three parameters that are easy to transpose, so the tests fix its value at
numbers where the three would differ, pin the two edges of the list-size range, and check the
bridge to list decoding on a code small enough to decide.
-/

open Finset Cslib.CodingTheory MathlibExt.Combinatorics.Coding.ListDecoding
open CSLibExt.Coding.RelaxedGeneralizedSingleton

namespace CSLibExtTest.Coding.RelaxedGeneralizedSingletonTests

/-! ### The radius -/

/-- At `s = 4`, `L = 2` and `R = 1/2`, the radius is `(2/3)(1 - 2/3) = 2/9`. Transposing `s`
and `L` would give a different value, as would dropping the `+1` in `s - L + 1`. -/
private example : relaxedGeneralizedSingletonRadius (1 / 2) 4 2 = 2 / 9 := by
  unfold relaxedGeneralizedSingletonRadius
  norm_num

/-- With `L = 1` the radius is half of `1 - sR/s`, the ordinary Singleton radius for unique
decoding at this folding parameter. -/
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
private example (s L : ℕ) :
    relaxedGeneralizedSingletonRadius 0 s L = ((L : ℝ) / (L + 1)) := by
  unfold relaxedGeneralizedSingletonRadius
  simp

/-! ### Attaining the bound -/

/-- The predicate requires the list size to be between one and the folding parameter, so a
list size of zero never attains the bound. -/
private example {𝔸 : Type} [DecidableEq 𝔸] {n : ℕ} (C : Finset (Fin n → 𝔸)) (R : ℝ) (s : ℕ) :
    ¬ AttainsRelaxedGeneralizedSingletonBound C R s 0 := by
  rintro ⟨h, -, -⟩
  exact absurd h (by norm_num)

/-- And neither does a list size above the folding parameter. -/
private example {𝔸 : Type} [DecidableEq 𝔸] {n : ℕ} (C : Finset (Fin n → 𝔸)) (R : ℝ) :
    ¬ AttainsRelaxedGeneralizedSingletonBound C R 2 3 := by
  rintro ⟨-, h, -⟩
  exact absurd h (by norm_num)

/-! ### List recovery with one symbol per list -/

/-- On the code of all words of length one over a two-symbol alphabet, list recovery at radius
zero with one symbol per list holds with list size one, since the one list leaves one
codeword. -/
private example : IsListRecoverable (univ : Finset (Fin 1 → Bool)) ((0 : ℕ) / (1 : ℕ) : ℝ) 1 1 := by
  rw [isListRecoverable_one_iff_isListDecodable (by norm_num)]
  intro y
  refine card_le_one.2 fun a ha b hb => ?_
  simp only [mem_filter, Nat.le_zero, hammingDist_eq_zero] at ha hb
  exact ha.2.symm.trans hb.2

/-- The same code is not list recoverable with list size zero: the received word is itself a
codeword. -/
private example :
    ¬ IsListRecoverable (univ : Finset (Fin 1 → Bool)) ((0 : ℕ) / (1 : ℕ) : ℝ) 1 0 := by
  rw [isListRecoverable_one_iff_isListDecodable (by norm_num)]
  intro h
  have := h (fun _ => true)
  rw [Nat.le_zero, card_eq_zero] at this
  have : (fun _ => true) ∈ (univ : Finset (Fin 1 → Bool)).filter
      fun c => hammingDist (fun _ => true) c ≤ 0 := by simp
  simp_all

end CSLibExtTest.Coding.RelaxedGeneralizedSingletonTests
