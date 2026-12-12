/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.BinaryEntropyCurvature
import Mathlib.Tactic

/-!
# Testing the curvature bounds away from the endpoints

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §5.1.2, Proposition 5.7(3), p. 135, concerns quadratic entropy loss.
The exact quarter-bias value and the numerical coefficients in this test are derived here.
-/

open Real Set MathlibExt.InformationTheory.BinaryEntropyCurvature

namespace MathlibExtTest.BinaryEntropyCurvature

/-- **Quarter-bias check with a quartic correction.** For success probability $1/4$, the
loss in nats is $3\ln(3)/4-\ln(2)$. It lies between $25/192$ and $3/32+\ln(2)/16$; the
quartic term raises the lower estimate above the tangent quadratic value $1/8$.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §5.1.2, Definition 5.6, p. 135, defines binary entropy in bits.
The conversion to nats and the certified finite interval at this bias are computed here. -/
public theorem quarter :
    let d := deficit (1 / 4) * log 2
    d = 3 / 4 * log 3 - log 2 ∧ 25 / 192 ≤ d ∧ d ≤ 3 / 32 + log 2 / 16 := by
  intro d
  have hl := log_pos (by norm_num : (1 : ℝ) < 2)
  have he : (1 / 4 : ℝ) ∈ Icc 0 (1 / 2) := by constructor <;> norm_num
  have ⟨lo, hi⟩ := quartic he
  constructor
  · dsimp [d, deficit]
    rw [sub_mul, div_mul_cancel₀ _ hl.ne', binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    norm_num only [negMulLog_def, show (1 / 2 - 1 / 4 : ℝ) = 1 / 4 by norm_num,
      show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, log_div, log_one]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; ring
  · field_simp [hl.ne'] at lo hi; dsimp [d]; constructor <;> nlinarith

end MathlibExtTest.BinaryEntropyCurvature
