/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.ParametricThreeAdicEulerDissection
import Mathlib.Tactic.NormNum

private noncomputable def progression (q : ℝ) (r j : ℕ) : ℝ :=
  ∏' k : ℕ, (1 - q ^ (r * 3 ^ j) * (q ^ 3 ^ (j + 1)) ^ k)

-- At p = 0 only level zero survives: this recovers all three residues, not only the units.
example (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    progression q 1 0 * progression q 2 0 * progression q 3 0 = ∏' k : ℕ, (1 - q * q ^ k) := by
  have h := MetaMathlibExt.tprod_qPochhammer_threeAdic_parametric q 0 hq hq'
  rw [tprod_eq_mulSingle 0 (fun j hj => by simp [zero_pow hj])] at h
  simpa [progression, div_eq_mul_inv, Real.rpow_neg_one] using h

-- At p = 1 there is no contribution from the denominator (Proposition 19, equation (153)).
example (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    ∏' j : ℕ, (progression q 1 j * progression q 2 j) = ∏' k : ℕ, (1 - q * q ^ k) := by
  simpa [progression] using MetaMathlibExt.tprod_qPochhammer_threeAdic_parametric q 1 hq hq'

-- Keep degrees 1 through 9 at q = 1/2 and p = -1. The odd level must invert its whole
-- block; the last level restores the degree-nine factor.
private def finiteRow (r j : ℕ) : ℚ :=
  ∏ k ∈ Finset.range (((9 / 3 ^ j) + 3 - r) / 3), (1 - (1 / 2 : ℚ) ^ ((3 * k + r) * 3 ^ j))

private def block (j : ℕ) : ℚ := finiteRow 1 j * finiteRow 2 j / finiteRow 3 j ^ (-2 : ℤ)

example : block 1 = 115154361 / 134217728 ∧
    block 0 * (block 1)⁻¹ * block 2 = ∏ k ∈ Finset.range 9, (1 - (1 / 2 : ℚ) ^ (k + 1)) := by
  norm_num [block, finiteRow, Finset.prod_range_succ]
