/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasTripleBinomialConvolution
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition
import Mathlib.Tactic.NormNum

/-! # Tests for the asymmetric alternating Lucas convolution -/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasAlternatingTripleBinomial

open MetaMathlibExt
open MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted (two_mul_lucasU_add)

-- At n=1 and p=1, the three contributions are 0, -32 and 12, and the closed form is -2·10·1.
example :
    (∑ k ∈ Finset.range (2 * 1 + 1),
        ((2 * 1).choose k * (4 * 1).choose k * (4 * 1).choose (2 * 1 + k) : ℤ) * (-1) ^ k *
          lucasU fibonacciLucasParams k * lucasV fibonacciLucasParams (2 * 1 - k)) = -20 ∧
      (-1 : ℤ) ^ (1 : ℕ) * ((2 * 1).choose 1 * (5 * 1).choose (2 * 1) : ℤ) *
        lucasU fibonacciLucasParams (2 * 1) = -20 := by
  have hv0 : lucasV fibonacciLucasParams 0 = 2 := by
    have h := two_mul_lucasU_add fibonacciLucasParams 1 0
    norm_num [lucasU_fibonacciLucasParams, Nat.fib] at h
    omega
  have hv1 : lucasV fibonacciLucasParams 1 = 1 := by
    have h := lucasU_two_mul_eq_lucasU_mul_lucasV fibonacciLucasParams 1
    norm_num [lucasU_fibonacciLucasParams, Nat.fib] at h
    omega
  norm_num [Finset.sum_range_succ, lucasU_fibonacciLucasParams, Nat.fib, hv0, hv1,
    Nat.choose_succ_succ]

example :
    ∑ k ∈ Finset.range (2 * 1 + 1),
        ((2 * 1).choose k * (4 * 1).choose k * (4 * 1).choose (2 * 1 + k) : ℤ) * (-1) ^ k *
          lucasU ⟨1, -1, by decide⟩ k * lucasV ⟨1, -1, by decide⟩ (2 * 1 - k) =
      (-1 : ℤ) ^ (1 : ℕ) * ((2 * 1).choose 1 * (5 * 1).choose (2 * 1) : ℤ) *
        lucasU ⟨1, -1, by decide⟩ (2 * 1) :=
  lucasU_lucasV_sum_choose_triple_alternating 1 1

end MathlibExtTest.NumberTheory.Recurrences.LucasAlternatingTripleBinomial
