/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.KArndtBivariateGeneratingFunction

open MetaMathlibExt PowerSeries

private lemma coeff_at (k : ℤ) (n m : ℕ) (hm : m ≤ n) :
    (coeff n (bivariateCountGF (kArndtCompositionCount k))).coeff m =
      (kArndtCompositionCount k n m : ℤ) := by
  classical
  rw [coeff_bivariateCountGF, Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow, mul_ite, hm]

-- The constant term counts the empty composition, not a singleton of weight zero.
example : coeff 0 (bivariateCountGF (kArndtCompositionCount 3)) = 1 := by
  rw [coeff_bivariateCountGF]
  simp [show kArndtCompositionCount 3 0 0 = 1 by decide]

-- A singleton is allowed independently of the shift.
example : coeff 1 (bivariateCountGF (kArndtCompositionCount (-3))) = Polynomial.X := by
  rw [coeff_bivariateCountGF]
  simp [Finset.sum_range_succ, show kArndtCompositionCount (-3) 1 0 = 0 by decide,
    show kArndtCompositionCount (-3) 1 1 = 1 by decide]

example : (coeff 1 (bivariateCountGF (kArndtCompositionCount (-3)))).coeff 2 = 0 := by
  rw [coeff_bivariateCountGF]
  simp [Finset.sum_range_succ, show kArndtCompositionCount (-3) 1 0 = 0 by decide,
    show kArndtCompositionCount (-3) 1 1 = 1 by decide, Polynomial.coeff_X]

-- At shift zero the first pair is (2, 1), which can be followed by a singleton.
example : (coeff 2 (bivariateCountGF (kArndtCompositionCount 0))).coeff 2 = 0 := by
  rw [coeff_at _ _ _ (by decide)]
  decide

example : (coeff 3 (bivariateCountGF (kArndtCompositionCount 0))).coeff 2 = 1 := by
  rw [coeff_at _ _ _ (by decide)]
  decide

example : (coeff 4 (bivariateCountGF (kArndtCompositionCount 0))).coeff 3 = 1 := by
  rw [coeff_at _ _ _ (by decide)]
  decide

-- For k = 3, (5, 1) is the unique pair of minimum weight, and k = 3 excludes (4, 1).
example : (coeff 5 (bivariateCountGF (kArndtCompositionCount 3))).coeff 2 = 0 := by
  rw [coeff_at _ _ _ (by decide)]
  decide

example : (coeff 6 (bivariateCountGF (kArndtCompositionCount 3))).coeff 2 = 1 := by
  rw [coeff_at _ _ _ (by decide)]
  decide

-- At k = -1, (1, 1) is allowed but (1, 2) is not; at k = -2 both weight-three pairs are allowed.
example : (coeff 2 (bivariateCountGF (kArndtCompositionCount (-1)))).coeff 2 = 1 := by
  rw [coeff_at _ _ _ (by decide)]
  decide

example : (coeff 3 (bivariateCountGF (kArndtCompositionCount (-1)))).coeff 2 = 1 := by
  rw [coeff_at _ _ _ (by decide)]
  decide

example : (coeff 3 (bivariateCountGF (kArndtCompositionCount (-2)))).coeff 2 = 2 := by
  rw [coeff_at _ _ _ (by decide)]
  decide

-- The weight-four coefficient for k = -3 includes all three pairs and all three possible triples.
example : coeff 4 (bivariateCountGF (kArndtCompositionCount (-3))) =
    Polynomial.X + 3 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  rw [coeff_bivariateCountGF]
  norm_num [Finset.sum_range_succ, show kArndtCompositionCount (-3) 4 0 = 0 by decide,
    show kArndtCompositionCount (-3) 4 1 = 1 by decide,
    show kArndtCompositionCount (-3) 4 2 = 3 by decide,
    show kArndtCompositionCount (-3) 4 3 = 3 by decide,
    show kArndtCompositionCount (-3) 4 4 = 1 by decide]

-- At k = -1 the cubic pair correction cancels, so the denominator simplifies.
example : bivariateCountGF (kArndtCompositionCount (-1)) *
    (1 - X - C (1 + Polynomial.X ^ 2) * X ^ 2 + X ^ 3) =
      (1 - X ^ 2) * (1 - X + C Polynomial.X * X) := by
  have h := bivariateCountGF_kArndt_neg 1 (by decide)
  simp only [map_sub, map_one] at h
  linear_combination h
