/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AntiPalindromicGeneratingFunction
import Mathlib.Tactic.NormNum

open MetaMathlibExt PowerSeries

example : bivariateCountGF antiPalindromicCompositionCount *
    (1 - X - X ^ 2 + X ^ 3 - C (2 * Polynomial.X ^ 2) * X ^ 3) =
      1 - X - X ^ 2 + X ^ 3 + C Polynomial.X * X - C Polynomial.X * X ^ 3 :=
  bivariateCountGF_antiPalindromic

-- The empty composition is counted only at weight zero; a positive singleton is unpaired.
example : antiPalindromicCompositionCount 0 0 = 1 := by decide
example : antiPalindromicCompositionCount 1 0 = 0 := by decide
example : antiPalindromicCompositionCount 0 1 = 0 := by decide
example : antiPalindromicCompositionCount 1 1 = 1 := by decide

example : coeff 0 (bivariateCountGF antiPalindromicCompositionCount) = 1 := by
  rw [coeff_bivariateCountGF]
  norm_num [Finset.sum_range_succ, show antiPalindromicCompositionCount 0 0 = 1 by decide]

example : coeff 1 (bivariateCountGF antiPalindromicCompositionCount) = Polynomial.X := by
  rw [coeff_bivariateCountGF]
  norm_num [Finset.sum_range_succ, show antiPalindromicCompositionCount 1 0 = 0 by decide,
    show antiPalindromicCompositionCount 1 1 = 1 by decide]

-- The first possible pair has parts 1 and 2, in either order. Equal mirrored parts do not count.
example : antiPalindromicCompositionCount 2 2 = 0 := by decide
example : coeff 3 (bivariateCountGF antiPalindromicCompositionCount) =
    Polynomial.X + 2 * Polynomial.X ^ 2 := by
  rw [coeff_bivariateCountGF]
  norm_num [Finset.sum_range_succ, show antiPalindromicCompositionCount 3 0 = 0 by decide,
    show antiPalindromicCompositionCount 3 1 = 1 by decide,
    show antiPalindromicCompositionCount 3 2 = 2 by decide,
    show antiPalindromicCompositionCount 3 3 = 0 by decide]

-- At weight six there can be two independently oriented pairs, or one pair and a center.
set_option maxRecDepth 4096 in
example : coeff 6 (bivariateCountGF antiPalindromicCompositionCount) =
    Polynomial.X + 4 * Polynomial.X ^ 2 + 8 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 4 := by
  rw [coeff_bivariateCountGF]
  norm_num [Finset.sum_range_succ, show antiPalindromicCompositionCount 6 0 = 0 by decide,
    show antiPalindromicCompositionCount 6 1 = 1 by decide,
    show antiPalindromicCompositionCount 6 2 = 4 by decide,
    show antiPalindromicCompositionCount 6 3 = 8 by decide,
    show antiPalindromicCompositionCount 6 4 = 4 by decide,
    show antiPalindromicCompositionCount 6 5 = 0 by decide,
    show antiPalindromicCompositionCount 6 6 = 0 by decide]
