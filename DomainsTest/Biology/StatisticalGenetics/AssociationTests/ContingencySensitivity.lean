/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.AssociationTests.ContingencySensitivity
import Mathlib.Tactic.NormNum

/-!
# Tests for the contingency-table sensitivities
-/

open Domains.Biology.StatisticalGenetics.AssociationTests.ContingencySensitivity

-- Allele-count arithmetic: `N = 3` alleles per group, `a = 2` case alleles among `m = 3` copies:
-- `P_obs = C(3,2) C(3,1)/C(6,3) = 9/20`; after one case individual's two tested alleles become
-- none, `(0, 1)`: `C(3,0) C(3,1)/C(6,1) = 1/2`.
private theorem p32 : pObs 3 2 3 = 9 / 20 := by
  unfold pObs
  rw [show Nat.choose 3 2 = 3 from rfl, show 3 - 2 = 1 from rfl, show Nat.choose 3 1 = 3 from rfl,
    show 2 * 3 = 6 from rfl, show Nat.choose 6 3 = 20 from rfl]
  norm_num

private theorem p01 : pObs 3 0 1 = 1 / 2 := by
  unfold pObs
  rw [show Nat.choose 3 0 = 1 from rfl, show 1 - 0 = 1 from rfl, show Nat.choose 3 1 = 3 from rfl,
    show 2 * 3 = 6 from rfl, show Nat.choose 6 1 = 6 from rfl]
  norm_num

-- The ratio identity at `k = 0`, `j = 1`: both sides equal `18`
-- (`9/20 · 2 · 1 · 4 · 5` and `1/2 · 3 · 2 · 2 · 3`).
example : pObs 3 2 3 * (2 * 1 * 4 * 5) = 18 ∧ pObs 3 0 1 * (3 * 2 * 2 * 3) = 18 := by
  rw [p32, p01]; norm_num

example : pObs 3 (0 + 2) (1 + 2) * (((0 : ℕ) + 2 : ℝ) * ((0 : ℕ) + 1) *
    (2 * ((3 : ℕ) : ℝ) - (1 : ℕ) - 1) * (2 * ((3 : ℕ) : ℝ) - (1 : ℕ))) =
    pObs 3 0 1 * ((((1 : ℕ) : ℝ) + 2) * (((1 : ℕ) : ℝ) + 1) * (((3 : ℕ) : ℝ) - (0 : ℕ) - 1) *
      (((3 : ℕ) : ℝ) - (0 : ℕ))) :=
  pObs_ratio (by norm_num) (by norm_num)

-- The extreme-table ratio at `N = 10` is `11 · 12/2 = 66`.
example : ((10 : ℝ) + 2) * (10 + 1) * (10 - 2 + 1) * (10 - 2 + 2) /
    (2 * 1 * (2 * 10 - (10 + 2) + 1) * (2 * 10 - (10 + 2) + 2)) = 66 := by
  rw [ratio_extreme (by norm_num) (by norm_num)]; norm_num

-- The allelic `χ²` sensitivity at `N = 100` is `800/102 < 8`; the trend sensitivity is below 16.
example : 8 * (100 : ℝ) / (100 + 2) < 8 := chi2_allelic_sens_lt (by norm_num)

example : 16 * (100 : ℝ) * (100 ^ 2 + 6 * 100 + 4) / ((100 ^ 2 + 8 * 100 - 4) * (100 + 18)) < 16 :=
  trend_sens_lt (by norm_num)

-- A balanced genotype table: `N = 6` alleles per group, case dosage counts `(1, 1, 1)` and control
-- counts `(0, 1, 2)` in 0/1/2 order, so `a = 3`, `m = 8`. Replacing one case dosage-2 genotype by
-- dosage 0 gives `(a, m) = (1, 6)`, with `P_obs = 8/33` and `3/77`, ratio `56/9`.
private theorem p38 : pObs 6 3 8 = 8 / 33 := by
  unfold pObs
  rw [show Nat.choose 6 3 = 20 from rfl, show 8 - 3 = 5 from rfl, show Nat.choose 6 5 = 6 from rfl,
    show 2 * 6 = 12 from rfl, show Nat.choose 12 8 = 495 from rfl]
  norm_num

private theorem p16 : pObs 6 1 6 = 3 / 77 := by
  unfold pObs
  rw [show Nat.choose 6 1 = 6 from rfl, show 6 - 1 = 5 from rfl, show Nat.choose 6 5 = 6 from rfl,
    show 2 * 6 = 12 from rfl, show Nat.choose 12 6 = 924 from rfl]
  norm_num

example : pObs 6 3 8 / pObs 6 1 6 = 56 / 9 := by
  rw [p38, p16]; norm_num
