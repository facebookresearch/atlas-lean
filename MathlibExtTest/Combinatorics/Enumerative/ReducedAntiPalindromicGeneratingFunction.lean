/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ReducedAntiPalindromicGeneratingFunction
import Mathlib.Tactic.NormNum

open MetaMathlibExt PowerSeries

example : bivariateCountGF reducedAntiPalindromicCompositionCount *
    (1 - X - X ^ 2 + X ^ 3 - C (Polynomial.X ^ 2) * X ^ 3) =
      1 - X - X ^ 2 + X ^ 3 + C Polynomial.X * X - C Polynomial.X * X ^ 3 :=
  bivariateCountGF_reducedAntiPalindromic

example (n : ℕ) : coeff n (bivariateCountGF reducedAntiPalindromicCompositionCount) =
    ∑ m ∈ Finset.range (n + 1),
      (reducedAntiPalindromicCompositionCount n m : Polynomial ℤ) * Polynomial.X ^ m :=
  coeff_bivariateCountGF reducedAntiPalindromicCompositionCount n

-- The empty composition contributes the constant term, and a singleton contributes one `y`.
example : coeff 0 (bivariateCountGF reducedAntiPalindromicCompositionCount) = 1 := by
  rw [coeff_bivariateCountGF]
  norm_num [Finset.sum_range_succ, show reducedAntiPalindromicCompositionCount 0 0 = 1 by decide]

example : coeff 1 (bivariateCountGF reducedAntiPalindromicCompositionCount) = Polynomial.X := by
  rw [coeff_bivariateCountGF]
  norm_num [Finset.sum_range_succ, show reducedAntiPalindromicCompositionCount 1 0 = 0 by decide,
    show reducedAntiPalindromicCompositionCount 1 1 = 1 by decide]

-- Weight three is the first weight at which a mirror pair is possible.
example : coeff 3 (bivariateCountGF reducedAntiPalindromicCompositionCount) =
    Polynomial.X + Polynomial.X ^ 2 := by
  rw [coeff_bivariateCountGF]
  norm_num [Finset.sum_range_succ, show reducedAntiPalindromicCompositionCount 3 0 = 0 by decide,
    show reducedAntiPalindromicCompositionCount 3 1 = 1 by decide,
    show reducedAntiPalindromicCompositionCount 3 2 = 1 by decide,
    show reducedAntiPalindromicCompositionCount 3 3 = 0 by decide]

-- Weight six is the first weight at which two mirror pairs are possible.
set_option maxRecDepth 4096 in
example : coeff 6 (bivariateCountGF reducedAntiPalindromicCompositionCount) =
    Polynomial.X + 2 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  rw [coeff_bivariateCountGF]
  norm_num [Finset.sum_range_succ, show reducedAntiPalindromicCompositionCount 6 0 = 0 by decide,
    show reducedAntiPalindromicCompositionCount 6 1 = 1 by decide,
    show reducedAntiPalindromicCompositionCount 6 2 = 2 by decide,
    show reducedAntiPalindromicCompositionCount 6 3 = 4 by decide,
    show reducedAntiPalindromicCompositionCount 6 4 = 1 by decide,
    show reducedAntiPalindromicCompositionCount 6 5 = 0 by decide,
    show reducedAntiPalindromicCompositionCount 6 6 = 0 by decide]
