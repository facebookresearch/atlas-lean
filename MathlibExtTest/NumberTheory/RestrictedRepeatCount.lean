/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RestrictedRepeatCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open PowerSeries MathlibExt.NumberTheory.OeisConjecturesWanted

attribute [local irreducible] restrictedRepeatCount

-- Enumerate short binary words by prepending either letter. The legality test
-- compares consecutive labels in the list of adjacent repeats.
private def binaryWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (binaryWords n).flatMap fun w ↦ [false :: w, true :: w]

private def legalBinary (w : List Bool) : Bool :=
  let repeats := (w.zip w.tail).filterMap fun (a, b) ↦ if a = b then some a else none
  (repeats.zip repeats.tail).all fun (a, b) ↦ a != b

example : ((binaryWords 4).filter legalBinary).length = 10 := by decide

-- Two occurrences of one repeated label, even when separated by different adjacent
-- letters, are forbidden unless another label actually repeats between them.
example : legalBinary [false, false, true, false, false] = false := by decide
example : legalBinary [false, false, true, true, false, false] = true := by decide

-- With no letters there is only the empty word. This uses the public formula,
-- not unfolding the count at the degenerate alphabet.
example : mk (fun n ↦ (restrictedRepeatCount 0 n : ℚ)) = 1 := by
  let d : PowerSeries ℚ := C (2 : ℚ) * X ^ 3 + C (4 : ℚ) * X ^ 2 + C (3 : ℚ) * X + 1
  have hn : 1 - (-(C (2 : ℚ) * X ^ 3) + -(C (4 : ℚ) * X ^ 2) + -(C (3 : ℚ) * X)) = d := by
    dsimp only [d]
    ring
  have h := restrictedRepeatCount_genFun 0
  norm_num at h
  change mk (fun n ↦ (restrictedRepeatCount 0 n : ℚ)) = _ * d⁻¹ at h
  rw [h, hn, PowerSeries.mul_inv_cancel d (by simp [d])]

example : restrictedRepeatCount 2 4 = 10 := by
  let f : PowerSeries ℚ := mk fun n ↦ (restrictedRepeatCount 2 n : ℚ)
  let d : PowerSeries ℚ := C (2 : ℚ) * X ^ 3 + -(C (2 : ℚ) * X ^ 2) + -X + 1
  have h : f = (X + 1) * d⁻¹ := by
    have h₂ := restrictedRepeatCount_genFun 2
    norm_num at h₂
    change f = _ at h₂
    simpa only [d, add_comm 1 X] using h₂
  have hm : f * d = X + 1 :=
    (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [d])).1 h
  have hd : f * d = (f * C (2 : ℚ)) * X ^ 3 + (f * C (-2 : ℚ)) * X ^ 2 +
      (f * C (-1 : ℚ)) * X ^ 1 + f := by
    rw [pow_one]
    simp only [d, map_neg, map_one]
    ring
  rw [hd] at hm
  have h0 := congrArg (coeff (R := ℚ) 0) hm
  have h1 := congrArg (coeff (R := ℚ) 1) hm
  have h2 := congrArg (coeff (R := ℚ) 2) hm
  have h4 := congrArg (coeff (R := ℚ) 4) hm
  simp only [map_add, coeff_mul_X_pow', coeff_mul_C, coeff_mk, f, coeff_one, coeff_X]
    at h0 h1 h2 h4
  norm_num at h0 h1 h2 h4
  have h0q : (restrictedRepeatCount 2 0 : ℚ) = 1 := by exact_mod_cast h0
  have h3 : (restrictedRepeatCount 2 3 : ℚ) = 6 := by exact_mod_cast restrictedRepeatCount_two_three
  have hval : (restrictedRepeatCount 2 4 : ℚ) = 10 := by linarith [h0q, h1, h2, h3, h4]
  exact_mod_cast hval
