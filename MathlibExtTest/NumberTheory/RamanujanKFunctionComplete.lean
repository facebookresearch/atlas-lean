/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.RamanujanKFunctionComplete

namespace MetaMathlibExt.RamanujanKFunctionCompleteTest

open MetaMathlibExt.QPochhammer

/-- Positive nonzero instantiation of `ramanujanK_eta_quotients` at `q = 1 / 2`. -/
example :
    let q : ℂ := 1 / 2
    qPochhammerInfRaw (q ^ 2) (q ^ 2) * qPochhammerInfRaw (q ^ 5) (q ^ 5) ^ 5 /
        (q * qPochhammerInfRaw q q * qPochhammerInfRaw (q ^ 10) (q ^ 10) ^ 5) =
      1 / ramanujanK q - ramanujanK q ∧
    qPochhammerInfRaw (q ^ 2) (q ^ 2) ^ 4 * qPochhammerInfRaw (q ^ 5) (q ^ 5) ^ 2 /
        (q * qPochhammerInfRaw q q ^ 2 * qPochhammerInfRaw (q ^ 10) (q ^ 10) ^ 4) =
      1 / ramanujanK q + 1 - ramanujanK q ∧
    qPochhammerInfRaw q q ^ 3 * qPochhammerInfRaw (q ^ 5) (q ^ 5) /
        (q * qPochhammerInfRaw (q ^ 2) (q ^ 2) * qPochhammerInfRaw (q ^ 10) (q ^ 10) ^ 3) =
      1 / ramanujanK q - 4 - ramanujanK q := by
  exact ramanujanK_eta_quotients (1 / 2) (by norm_num) (by norm_num)

/-- Positive non-real complex instantiation of `ramanujanK_eta_quotients` at `q = I / 2`. -/
example :
    let q : ℂ := Complex.I / 2
    qPochhammerInfRaw (q ^ 2) (q ^ 2) * qPochhammerInfRaw (q ^ 5) (q ^ 5) ^ 5 /
        (q * qPochhammerInfRaw q q * qPochhammerInfRaw (q ^ 10) (q ^ 10) ^ 5) =
      1 / ramanujanK q - ramanujanK q ∧
    qPochhammerInfRaw (q ^ 2) (q ^ 2) ^ 4 * qPochhammerInfRaw (q ^ 5) (q ^ 5) ^ 2 /
        (q * qPochhammerInfRaw q q ^ 2 * qPochhammerInfRaw (q ^ 10) (q ^ 10) ^ 4) =
      1 / ramanujanK q + 1 - ramanujanK q ∧
    qPochhammerInfRaw q q ^ 3 * qPochhammerInfRaw (q ^ 5) (q ^ 5) /
        (q * qPochhammerInfRaw (q ^ 2) (q ^ 2) * qPochhammerInfRaw (q ^ 10) (q ^ 10) ^ 3) =
      1 / ramanujanK q - 4 - ramanujanK q := by
  refine ramanujanK_eta_quotients (Complex.I / 2) ?_ ?_
  · rw [norm_div, Complex.norm_I, Complex.norm_ofNat]
    norm_num
  · exact div_ne_zero Complex.I_ne_zero two_ne_zero

/-- Positive nonzero instantiation of `ramanujan_theta_level_ten` at `q = 1 / 2`. -/
example :
    let q : ℂ := 1 / 2
    ramanujanThetaRaw q q ^ 5 / ramanujanThetaRaw (q ^ 5) (q ^ 5) +
        ramanujanThetaRaw (-q ^ 2) (-q ^ 2) ^ 5 / ramanujanThetaRaw (-q ^ 10) (-q ^ 10) +
        2 * (qPochhammerInfRaw (-q) (-q) ^ 5 / qPochhammerInfRaw (-q ^ 5) (-q ^ 5)) =
      4 * (ramanujanThetaRaw q (q ^ 3) ^ 5 / ramanujanThetaRaw (q ^ 5) ((q ^ 5) ^ 3)) ∧
    ramanujanThetaRaw q q ^ 2 * ramanujanThetaRaw (q ^ 5) (q ^ 5) ^ 2 -
        ramanujanThetaRaw (-q) (-q) ^ 2 * ramanujanThetaRaw (-q ^ 5) (-q ^ 5) ^ 2 -
        16 * q ^ 3 * ramanujanThetaRaw (q ^ 2) ((q ^ 2) ^ 3) ^ 2 *
          ramanujanThetaRaw (q ^ 10) ((q ^ 10) ^ 3) ^ 2 =
      8 * q * qPochhammerInfRaw (q ^ 2) (q ^ 2) ^ 2 * qPochhammerInfRaw (q ^ 10) (q ^ 10) ^ 2 := by
  exact ramanujan_theta_level_ten (1 / 2) (by norm_num)

/-- Positive boundary instantiation of `ramanujan_theta_level_ten` at `q = 0`. -/
example :
    let q : ℂ := 0
    ramanujanThetaRaw q q ^ 5 / ramanujanThetaRaw (q ^ 5) (q ^ 5) +
        ramanujanThetaRaw (-q ^ 2) (-q ^ 2) ^ 5 / ramanujanThetaRaw (-q ^ 10) (-q ^ 10) +
        2 * (qPochhammerInfRaw (-q) (-q) ^ 5 / qPochhammerInfRaw (-q ^ 5) (-q ^ 5)) =
      4 * (ramanujanThetaRaw q (q ^ 3) ^ 5 / ramanujanThetaRaw (q ^ 5) ((q ^ 5) ^ 3)) ∧
    ramanujanThetaRaw q q ^ 2 * ramanujanThetaRaw (q ^ 5) (q ^ 5) ^ 2 -
        ramanujanThetaRaw (-q) (-q) ^ 2 * ramanujanThetaRaw (-q ^ 5) (-q ^ 5) ^ 2 -
        16 * q ^ 3 * ramanujanThetaRaw (q ^ 2) ((q ^ 2) ^ 3) ^ 2 *
          ramanujanThetaRaw (q ^ 10) ((q ^ 10) ^ 3) ^ 2 =
      8 * q * qPochhammerInfRaw (q ^ 2) (q ^ 2) ^ 2 * qPochhammerInfRaw (q ^ 10) (q ^ 10) ^ 2 := by
  exact ramanujan_theta_level_ten 0 (by norm_num)

/-- Negative boundary test for `ramanujanK_eta_quotients`: when `q = 0`, the disk hypothesis
`‖(0 : ℂ)‖ < 1` still holds, but `q ≠ 0` fails, and both the second and third eta-quotient
identities genuinely fail (`0 ≠ 1` and `0 ≠ -4`). -/
example :
    ‖(0 : ℂ)‖ < 1 ∧
    ¬ (qPochhammerInfRaw ((0 : ℂ) ^ 2) ((0 : ℂ) ^ 2) ^ 4 *
          qPochhammerInfRaw ((0 : ℂ) ^ 5) ((0 : ℂ) ^ 5) ^ 2 /
          ((0 : ℂ) * qPochhammerInfRaw 0 0 ^ 2 *
            qPochhammerInfRaw ((0 : ℂ) ^ 10) ((0 : ℂ) ^ 10) ^ 4) =
        1 / ramanujanK 0 + 1 - ramanujanK 0) ∧
    ¬ (qPochhammerInfRaw (0 : ℂ) 0 ^ 3 * qPochhammerInfRaw ((0 : ℂ) ^ 5) ((0 : ℂ) ^ 5) /
          ((0 : ℂ) * qPochhammerInfRaw ((0 : ℂ) ^ 2) ((0 : ℂ) ^ 2) *
            qPochhammerInfRaw ((0 : ℂ) ^ 10) ((0 : ℂ) ^ 10) ^ 3) =
        1 / ramanujanK 0 - 4 - ramanujanK 0) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · simp [ramanujanK_zero]
  · simp [ramanujanK_zero]

end MetaMathlibExt.RamanujanKFunctionCompleteTest
