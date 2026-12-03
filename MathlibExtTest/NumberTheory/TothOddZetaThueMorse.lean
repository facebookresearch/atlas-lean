/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.TothOddZeta

/-! # Regression for the cubic paperfolding and Thue–Morse series -/

namespace MathlibExtTest.NumberTheory.TothOddZetaThueMorse

open MetaMathlibExt
open MathlibExt.Analysis.Ramanujan.Part1Ch5.Entry10bEuleriansymmetry (chapter5EulerEven)
open MathlibExt.Combinatorics.ReducedComplexitiesWanted
  (paperfoldingSeq paperfoldingSeq_even paperfoldingSeq_odd)

-- In the zero-based indexing, the first four paperfolding bits belong to denominators 1–4.
example : [paperfoldingSeq 0, paperfoldingSeq 1, paperfoldingSeq 2, paperfoldingSeq 3] =
    [false, false, true, false] := by
  have h₀ : paperfoldingSeq 0 = false := by simpa using paperfoldingSeq_even 0
  have h₁ : paperfoldingSeq 1 = false := by simpa [h₀] using paperfoldingSeq_odd 0
  have h₂ : paperfoldingSeq 2 = true := by simpa using paperfoldingSeq_even 1
  have h₃ : paperfoldingSeq 3 = false := by simpa [h₁] using paperfoldingSeq_odd 1
  rw [h₀, h₁, h₂, h₃]

-- The source's first five Thue–Morse bits are 0, 1, 1, 0, 1.
-- Compute the four-term numerator sum and the parity-split expression independently.
private def t (n : ℕ) : ℚ := [0, 1, 1, 0, 1].getD n 0
private def f (n : ℕ) : ℕ := [0, 0, 1, 0].getD n 0
private def c (n : ℕ) : ℚ := 1 / ((n : ℚ) + 1) ^ 3

example : (∑ n ∈ Finset.range 4, (28 * (2 * (f n : ℚ) - 1) + (9 * t n + 7 * t (n + 1)) / 8)
    * c n) = -410851 / 13824 := by
  norm_num [Finset.sum_range_succ, t, f, c, List.getD]

-- Finite parity splitting leaves a boundary correction from blocks of length four and two.
example : (∑ n ∈ Finset.range 4, c n) +
    ((∑ n ∈ Finset.range 4, (t n - t (n + 1)) * c n) -
      (∑ n ∈ Finset.range 2, (t n - t (n + 1)) * c n)) / 8 -
    28 * (∑ n ∈ Finset.range 4, (-1 : ℚ) ^ f n * c n) = -410851 / 13824 := by
  norm_num [Finset.sum_range_succ, t, f, c, List.getD]

example : riemannZeta 3 - ((|chapter5EulerEven 1| : ℤ) : ℂ) * (Real.pi : ℂ) ^ 3 =
    ((∑' n : ℕ, (28 * (2 * ((paperfoldingSeq n).toNat : ℝ) - 1) +
      (9 * ((thueMorse n).toNat : ℝ) + 7 * ((thueMorse (n + 1)).toNat : ℝ)) / 8) /
        ((n + 1 : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) := by
  have h := riemannZeta_two_mul_add_one_sub_eq_tsum_paperfolding_thueMorse 1 (by decide)
  norm_num [Nat.factorial] at h
  simpa only [div_eq_inv_mul, Nat.cast_add, Nat.cast_one, mul_one] using h

end MathlibExtTest.NumberTheory.TothOddZetaThueMorse
