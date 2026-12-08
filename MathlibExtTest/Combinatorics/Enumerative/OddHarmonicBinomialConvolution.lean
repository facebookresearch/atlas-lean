/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.OddHarmonicBinomialConvolution
import Mathlib.Tactic.NormNum

open Finset MetaMathlibExt

-- At n = 0 the left sum is empty and all terms on the right vanish for every power.
example (r : ℕ) : (∑ k ∈ range (r + 1), (4 : ℚ) ^ k / k.centralBinom * k.factorial *
    (Nat.stirlingSecond r k : ℚ) * (Nat.choose 0 k : ℚ) * (oddHarmonic 0 - oddHarmonic k)) = 0 := by
  have h := sum_four_pow_centralBinom_one_sub_oddHarmonic_eq_stirling 0 r
  simpa using h.symm

-- Here r > n: the k = 4 term on the Stirling side must vanish. Evaluate both sums directly.
example : (∑ k ∈ range 3, (4 : ℚ) ^ k / (2 * ((3 - k : ℕ) : ℚ) - 1) *
    ((3 - k).centralBinom : ℚ) * (k : ℚ) ^ 4 * (1 - oddHarmonic (3 - k - 1))) = 512 := by
  decide +kernel

example : ((3 : ℕ).centralBinom : ℚ) * ∑ k ∈ range 5, (4 : ℚ) ^ k / k.centralBinom *
    k.factorial * (Nat.stirlingSecond 4 k : ℚ) * (Nat.choose 3 k : ℚ) *
      (oddHarmonic 3 - oddHarmonic k) = 512 := by decide +kernel
