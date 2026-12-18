/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.DecayRecoveryConstantSupply
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Physics.DecayRecoveryConstantSupply`

Positive nonzero test for `decayRecovery_constantSupply` at $q = 6$, $k = 2$, $a = 2$, $r = 1$
($N_\infty = 3$, $a + r = N_\infty$, $t_{1/2} = \ln 2 / 2$), plus a negative boundary test
dropping only $k > 0$ ($k = 0$, $q = 6$, $a = 2$, $r = 1$) where the explicit exponential recovery
formula fails at $t = 1$ ($N_r(1) = 7 \ne 1 = N_\infty + (r - N_\infty) e^0$).
-/

open WantedExt.Physics
open MathlibExt.Biology.Biophysics.CompartmentKinetics
  (amount steadyAmount halfLife amount_rate_zero)

namespace DomainsTest.Physics.DecayRecoveryConstantSupply

/-- Positive nonzero test at `q = 6`, `k = 2`, `a = 2`, `r = 1` (`Ninf = 3`, `a + r = Ninf`):
verifies initial values, half-life normalized growth and decay `= 1 / 2`, and total amount
`3` and total activity `6` at `t = 5`. -/
example :
    let Ninf := steadyAmount 2 6
    let Ns := amount 2 0 2
    let Nr := amount 2 6 1
    Ns 0 = 2 ∧ Nr 0 = 1 ∧ Ninf = 3 ∧
      (Nr (halfLife 2) - Nr 0) / (Ninf - 1) = (1 / 2 : ℝ) ∧
      (Ns 0 - Ns (halfLife 2)) / 2 = (1 / 2 : ℝ) ∧
      Ns 5 + Nr 5 = 3 ∧ 2 * Ns 5 + 2 * Nr 5 = 6 := by
  intro Ninf Ns Nr
  have h := decayRecovery_constantSupply (q := 6) (k := 2) (a := 2) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hNinf : steadyAmount 2 6 = 3 := by dsimp only [steadyAmount]; norm_num
  have hnorm := h.2.2.2.2.2.1 (by norm_num) (by rw [hNinf]; norm_num)
  have hcons := h.2.2.2.2.2.2 (by rw [hNinf]; norm_num) 5
  exact ⟨h.1.1, h.1.2.1, hNinf, hnorm.2.1, hnorm.2.2, by rw [hcons.1, hNinf], hcons.2⟩

/-- Negative boundary test: taking `k = 0` (dropping ONLY `0 < k`) with `q = 6 ≥ 0`,
`a = 2 ≥ 0`, `r = 1 ≥ 0`, the explicit exponential recovery formula
`Nr t = Ninf + (r - Ninf) * exp (-k * t)` fails at `t = 1` (`Nr 1 = 7 ≠ 1`). -/
example :
    (0 : ℝ) ≤ 6 ∧ ¬ ((0 : ℝ) < 0) ∧ (0 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ 1 ∧
      amount 0 6 1 1 ≠ steadyAmount 0 6 + (1 - steadyAmount 0 6) * Real.exp (-0 * 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [amount_rate_zero]
  simp only [steadyAmount, div_zero, sub_zero, neg_zero, Real.exp_zero, mul_one, zero_add]
  norm_num

/-- General nonzero-rate test at `q = -6`, `k = -2`, `a = -2`, `r = 5` (`Ninf = 3`,
`a + r = Ninf`): verifies `decayRecovery_constantSupply_of_ne_zero` without sign assumptions. -/
example :
    let Ninf := steadyAmount (-2) (-6)
    let Ns := amount (-2) 0 (-2)
    let Nr := amount (-2) (-6) 5
    Ninf = 3 ∧
      (Nr (halfLife (-2)) - Nr 0) / (Ninf - 5) = (1 / 2 : ℝ) ∧
      (Ns 0 - Ns (halfLife (-2))) / (-2) = (1 / 2 : ℝ) ∧
      Ns 1 + Nr 1 = 3 := by
  intro Ninf Ns Nr
  have h := decayRecovery_constantSupply_of_ne_zero (q := -6) (k := -2) (a := -2) (r := 5)
    (by norm_num)
  have hNinf : steadyAmount (-2) (-6) = 3 := by dsimp only [steadyAmount]; norm_num
  have hnorm := h.2.2.2.2.2.1 (by norm_num) (by rw [hNinf]; norm_num)
  have hcons := h.2.2.2.2.2.2 (by rw [hNinf]; norm_num) 1
  exact ⟨hNinf, hnorm.2.1, hnorm.2.2, by rw [hcons.1, hNinf]⟩

end DomainsTest.Physics.DecayRecoveryConstantSupply
