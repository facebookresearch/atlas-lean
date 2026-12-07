/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ArndtLastPartGeneratingFunction

open MetaMathlibExt PowerSeries

-- The empty composition contributes 1; no nonempty composition has last part zero.
example : coeff 0 (bivariateCountGF arndtLastPartCount) = 1 := by
  simp [coeff_bivariateCountGF, arndtLastPartCount]

private lemma coeff_lastPart (n j : ℕ) (h : j ≤ n) :
    (coeff n (bivariateCountGF arndtLastPartCount)).coeff j = (arndtLastPartCount n j : ℤ) := by
  rw [coeff_bivariateCountGF, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff, h, ↓reduceIte]

example : (coeff 1 (bivariateCountGF arndtLastPartCount)).coeff 0 = 0 := by
  rw [coeff_lastPart _ _ (by decide)]
  decide

-- At weight 6 and last part 3 the pair cannot yet occur. At weight 7 it first contributes.
example : (coeff 6 (bivariateCountGF arndtLastPartCount)).coeff 3 = 1 := by
  rw [coeff_lastPart _ _ (by decide), arndtLastPartCount_eq 6 3 (by decide) (by decide)]
  decide

example : (coeff 7 (bivariateCountGF arndtLastPartCount)).coeff 3 = 2 := by
  rw [coeff_lastPart _ _ (by decide), arndtLastPartCount_eq 7 3 (by decide) (by decide)]
  decide

-- Both terminal blocks contribute more than one composition at weight 6 and last part 1.
example : (coeff 6 (bivariateCountGF arndtLastPartCount)).coeff 1 = 4 := by
  rw [coeff_lastPart _ _ (by decide)]
  exact_mod_cast arndtLastPartCount_six.1
