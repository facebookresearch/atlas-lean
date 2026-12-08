/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionCompProdSumPellFibTribCompProdSumPellFibTrib

/-! # Tests for the Pell–Fibonacci–tribonacci triple sum -/

namespace MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionCompProdSumPellFibTrib

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted MetaMathlibExt

/-- The Pell, Fibonacci and tribonacci sequences, in the order of the triple sum. -/
private abbrev seqs : Fin 3 → ℕ → ℤ :=
  fun i k => ![fun t => (pellNumber t : ℤ), fibStep 2, fibStep 3] i k

-- At n = 5 the triple sum, computed directly from the compositions, is 14; the theorem
-- transfers this to the closed side, P₆ + F₇ - T₈ - ∑ Pⱼ T₅₋ⱼ = 70 + 13 - 44 - 25.
example :
    (pellNumber 6 : ℤ) + fibStep 2 7 - fibStep 3 8 -
        ∑ j ∈ Finset.range 6, (pellNumber j : ℤ) * fibStep 3 (5 - j) = 14 :=
  (compProdSum_pell_fib_trib 5).symm.trans (by decide)

-- At n = 7 the theorem evaluates the triple sum through its closed side:
-- P₈ + F₉ - T₁₀ - ∑ Pⱼ T₇₋ⱼ = 408 + 34 - 149 - 170 = 123.
example : compProdSum seqs 7 = 123 := by
  rw [compProdSum_pell_fib_trib]
  decide

-- Corollary: below degree 3 no composition has all parts positive, so the triple sum vanishes
-- and the Pell–tribonacci convolution equals P_{n+1} + F_{n+2} - T_{n+3}.
example (n : ℕ) (hn : n ≤ 2) :
    ∑ j ∈ Finset.range (n + 1), (pellNumber j : ℤ) * fibStep 3 (n - j) =
      (pellNumber (n + 1) : ℤ) + fibStep 2 (n + 2) - fibStep 3 (n + 3) := by
  have h := compProdSum_pell_fib_trib n
  have h₀ : compProdSum seqs n = 0 := by
    obtain _ | _ | _ | n := n
    · decide
    · decide
    · decide
    · omega
  change compProdSum seqs n = _ at h
  omega

end MathlibExtTest.Combinatorics.Enumerative.FibStepConvolutionCompProdSumPellFibTrib
