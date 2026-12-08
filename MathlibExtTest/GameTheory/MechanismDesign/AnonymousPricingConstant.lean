/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests for the constant `C*`

`C*` lies strictly between `2` and `3` and is at least `5/2`; the series and integral forms of
`Q` agree; `R' = p Q'` and both derivatives are negative at `p = 2`; neither derivative formula is
a derivative at the boundary `p = 1`; the Lemma 4 closed form is antitone with value `C*` at
`γ = 1`. -/

open Set
open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

example : 5 / 2 ≤ cStar ∧ cStar < 3 := ⟨five_halves_le_cStar, cStar_lt_three⟩

example : 2 < cStar := two_lt_cStar

-- Boundary: `C*` is not the factor `2`.
example : cStar ≠ 2 := ne_of_gt two_lt_cStar

-- Series and integral forms of `Q` agree at `p = 2`.
example : Q 2 = ∫ v in Ioi (2 : ℝ), -RDeriv v / v := Q_eq_setIntegral (by norm_num)

example : HasDerivAt R (2 * QDeriv 2) 2 ∧ HasDerivAt R (RDeriv 2) 2 :=
  ⟨hasDerivAt_R (by norm_num), hasDerivAt_R' (by norm_num)⟩

example : 2 * QDeriv 2 < QDeriv 2 ∧ QDeriv 2 < 0 := R_deriv_lt_Q_deriv (by norm_num)

example : Q 3 < Q 2 := strictAntiOn_Q (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 3)
  (by norm_num)

example : contValue 1 = cStar ∧ contValue 3 ≤ contValue 2 :=
  ⟨contValue_one, antitone_contValue (by norm_num)⟩

-- `Q` uses the repository's dilogarithm `Real.li2PowerSeries`.
example : Q 2 = -Real.log (1 - (2 ^ 2)⁻¹) - Real.li2PowerSeries ((2 ^ 2)⁻¹) / 2 := rfl

example : Q 2 = Real.log (2 ^ 2 / (2 ^ 2 - 1)) - Real.li2PowerSeries (1 / 2 ^ 2) / 2 :=
  Q_eq_log_div (by norm_num)

-- The values of `Q`, hence of `C*`, are those of the explicit series.
example (x : ℝ) : Q x = -Real.log (1 - (x ^ 2)⁻¹) -
    (∑' k : ℕ, ((x ^ 2)⁻¹) ^ (k + 1) / ((k : ℝ) + 1) ^ 2) / 2 := by
  rw [Q, Real.li2PowerSeries_eq_tsum]

-- The positivity statement used in the pricing results has domain `(1, ∞)`.
example : 0 < Q 2 := Q_pos (by norm_num)

-- The derivative identities proved for `p > 1` do not extend to the boundary `p = 1`: `Q` and `R`
-- tend to `∞` from the right, so neither has a derivative there.
example : ¬ HasDerivAt Q (QDeriv 1) 1 := fun h =>
  not_tendsto_atTop_of_tendsto_nhds (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    tendsto_Q_one

example : ¬ HasDerivAt R (RDeriv 1) 1 := fun h =>
  not_tendsto_atTop_of_tendsto_nhds (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    tendsto_R_one
