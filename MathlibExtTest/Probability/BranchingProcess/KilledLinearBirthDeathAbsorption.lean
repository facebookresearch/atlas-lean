/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.KilledLinearBirthDeathAbsorption

/-! Tests for the killing probability of the linear birth–death process with killing:

* values of the least zero `riccatiRoot` of the Riccati field: `1` without killing when `b = d`,
  `1 / 2` for `b = 0`, `d = κ = 1`, and `2 - √2` for `b = 1`, `d = 2`, `κ = 1`;
* the killing probability with no births, death and killing rates `1` (`1 - (1 / 2) ^ n`), and
  with no births and no deaths (`1` from `n ≥ 1` individuals);
* the closed form from one individual for `b = d = κ = 1`, `(√5 - 1) / 2`, and the first-step
  equation it solves;
* no killing: `killingProb b d 0 n = 0`, and from `n` individuals `1 - (1 - P) ^ n`.
-/

open Set Real

namespace MathlibExtTest.Probability.KilledLinearBirthDeathAbsorption

open MathlibExt.Probability.KilledLinearBirthDeath

/-- Without killing and with `b = d = 1`, the least zero of `z² - 2 z + 1` is `1`. -/
example : riccatiRoot 1 1 0 = 1 := by
  norm_num [riccatiRoot]

/-- With no births and `d = κ = 1`, the Riccati field `1 - 2 z` vanishes at `1 / 2`. -/
example : riccatiRoot 0 1 1 = 1 / 2 := by
  rw [riccatiRoot, show ((0 : ℝ) + 1 + 1) ^ 2 - 4 * 0 * 1 = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- For `b = 1`, `d = 2`, `κ = 1`: `riccatiRoot = 4 / (4 + √8) = 2 - √2`, a zero of
`z² - 4 z + 2`. -/
example : riccatiRoot 1 2 1 = 2 - √2 := by
  have h8 : √((1 + 2 + 1 : ℝ) ^ 2 - 4 * 1 * 2) = 2 * √2 := by
    rw [show ((1 + 2 + 1 : ℝ) ^ 2 - 4 * 1 * 2) = 2 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h2pos : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  rw [riccatiRoot, h8, div_eq_iff (by positivity)]
  nlinarith

/-- With no births and death and killing rates `1`, each individual dies before it is killed
with probability `1 / 2`, so the process started from `n` individuals is killed with probability
`1 - (1 / 2) ^ n`. -/
example (n : ℕ) : killingProb 0 1 1 n = 1 - (1 / 2) ^ n := by
  rw [killingProb_eq le_rfl zero_le_one zero_lt_one, riccatiRoot,
    show ((0 : ℝ) + 1 + 1) ^ 2 - 4 * 0 * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- With no births and no deaths, the process started from `n ≥ 1` individuals is killed almost
surely: `riccatiRoot 0 0 κ = 0`. -/
example {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) : killingProb 0 0 κ n = 1 := by
  have h0 : riccatiRoot 0 0 κ = 0 := by simp [riccatiRoot]
  rw [killingProb_eq le_rfl le_rfl hκ, h0, zero_pow (by omega), sub_zero]

/-- With `b = d = κ = 1`, the killing probability from one individual is `(√5 - 1) / 2`. -/
example : killingProb 1 1 1 1 = (√5 - 1) / 2 := by
  rw [killingProb_one_eq zero_lt_one zero_le_one zero_le_one (Or.inl zero_lt_one),
    show ((1 : ℝ) + 1 + 1) ^ 2 - 4 * 1 * 1 = 5 by norm_num]
  ring

/-- The first-step equation for `b = d = κ = 1`: `3 P = 1 - (1 - P)² + 1`, that is
`P² + P - 1 = 0`, solved by `P = (√5 - 1) / 2`. -/
example : (1 + 1 + 1 : ℝ) * ((√5 - 1) / 2) =
    1 * 0 + 1 * (1 - (1 - (√5 - 1) / 2) ^ 2) + 1 * 1 := by
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  linear_combination (1 / 4 : ℝ) * h5

/-- The first-step equation characterises the killing probability among the numbers of
`[0, 1]`. -/
example (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1)
    (h : (1 + 1 + 1 : ℝ) * x = 1 * 0 + 1 * (1 - (1 - x) ^ 2) + 1 * 1) :
    x = killingProb 1 1 1 1 :=
  (killingProb_one_first_step zero_le_one zero_le_one zero_lt_one).2 x hx h

/-- Without killing, the process is never killed. -/
example (n : ℕ) : killingProb 2 3 0 n = 0 :=
  killingProb_eq_zero (by norm_num) (by norm_num) n

/-- From `n` individuals: `1 - (1 - P) ^ n`, here for `b = 0`, `d = κ = 1`, where `P = 1 / 2`. -/
example (n : ℕ) : killingProb 0 1 1 n = 1 - (1 - killingProb 0 1 1 1) ^ n :=
  killingProb_eq_one_sub_pow le_rfl zero_le_one zero_le_one n

end MathlibExtTest.Probability.KilledLinearBirthDeathAbsorption
