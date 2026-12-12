/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NLagrangeSecondHurwitz
import Mathlib.Tactic.NormNum

open MetaMathlibExt

example {x : ℝ} (hx : Irrational x) (h : ¬ ∃ a b c d : ℤ, |a*d-b*c|=1 ∧
    x=(a*Real.goldenRatio+b)/(c*Real.goldenRatio+d)) :
    {q : ℚ | |x-q| < 1 / (Real.sqrt 8 * (q.den:ℝ)^2)}.Nonempty :=
  (infinite_sqrt_eight_approximants_of_not_golden hx h).nonempty

-- The mixed-tail result is genuinely stronger than the second constant.
example {x : ℝ} (hx : Irrational x)
    (h : ∀ᶠ k : ℕ in Filter.atTop, ⌊(fun y : ℝ ↦ (Int.fract y)⁻¹)^[k] x⌋ ≤ 2)
    (h₁ : ∃ᶠ k : ℕ in Filter.atTop, ⌊(fun y : ℝ ↦ (Int.fract y)⁻¹)^[k] x⌋ = 1)
    (h₂ : ∃ᶠ k : ℕ in Filter.atTop, ⌊(fun y : ℝ ↦ (Int.fract y)⁻¹)^[k] x⌋ = 2) :
    (Real.sqrt 8 : EReal) < nLagrangeApproximability 1 x :=
  (EReal.coe_lt_coe_iff.mpr (by norm_num [Real.sqrt_lt'] : Real.sqrt 8 < (17/6 : ℝ))).trans_le
    (lagrange_mixed_one_two_lower_bound hx h h₁ h₂)
