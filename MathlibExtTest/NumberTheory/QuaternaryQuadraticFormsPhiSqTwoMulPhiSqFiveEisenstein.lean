/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuaternaryQuadraticFormsPhiSqTwoMulPhiSqFiveEisenstein
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.PhiSqMulPhiSqTenEisenstein

/-!
# Tests for the Eisenstein formula for `φ(q²)²φ(q⁵)²`

We apply the formula at `q = 1/2` and derive the theta-product difference identity at `q = I/2`.
Both points are nonzero and lie in the open unit disk.

Source: K. R. Vasuki and P. Nagendra, *On Certain Quaternary Quadratic Forms*,
INTEGERS 25 (2025), Article A24, Lemma 3.3, Equation (3.14).
-/

namespace MathlibExtTest.NumberTheory.QuaternaryQuadraticFormsPhiSqTwoMulPhiSqFiveEisenstein

open MetaMathlibExt

local notation "𝔣" x:max => QPochhammer.qPochhammerInfRaw x x
local notation "φ" x:max => ramanujanThetaRaw x x
local notation "𝐏" x:max =>
  (1 - 24 * tsum fun m : ℕ => ((m + 1 : ℕ) : ℂ) * x ^ (m + 1) / (1 - x ^ (m + 1)))
local notation "q₀" => (1 / 2 : ℂ)
local notation "q₁" => (Complex.I / 2)

example : (φ (q₀ ^ 2)) ^ 2 * (φ (q₀ ^ 5)) ^ 2 =
    -(1 / 36) * (𝐏 q₀ - 𝐏 (q₀ ^ 2) + 2 * 𝐏 (q₀ ^ 4) + 5 * 𝐏 (q₀ ^ 5) - 8 * 𝐏 (q₀ ^ 8)
        - 5 * 𝐏 (q₀ ^ 10) + 10 * 𝐏 (q₀ ^ 20) - 40 * 𝐏 (q₀ ^ 40))
      - 2 / 3 * q₀ * (𝔣 (q₀ ^ 2)) ^ 2 * (𝔣 (q₀ ^ 10)) ^ 2
      + 8 / 3 * q₀ ^ 2 * (𝔣 (q₀ ^ 4)) ^ 2 * (𝔣 (q₀ ^ 20)) ^ 2
      - 4 * q₀ ^ 3 * ((𝔣 (q₀ ^ 4)) ^ 5 * 𝔣 (q₀ ^ 10) * (𝔣 (q₀ ^ 40)) ^ 2
        / (𝔣 (q₀ ^ 2) * (𝔣 (q₀ ^ 8)) ^ 2 * 𝔣 (q₀ ^ 20))) := by
  exact phi_sq_two_mul_phi_sq_five_eisenstein q₀ (by norm_num [norm_div])

example : (φ q₁) ^ 2 * (φ (q₁ ^ 10)) ^ 2 - (φ (q₁ ^ 2)) ^ 2 * (φ (q₁ ^ 5)) ^ 2 =
    4 * q₁ * (𝔣 (q₁ ^ 2)) ^ 2 * (𝔣 (q₁ ^ 10)) ^ 2 +
      8 * q₁ ^ 3 * ((𝔣 (q₁ ^ 4)) ^ 5 * 𝔣 (q₁ ^ 10) * (𝔣 (q₁ ^ 40)) ^ 2
        / (𝔣 (q₁ ^ 2) * (𝔣 (q₁ ^ 8)) ^ 2 * 𝔣 (q₁ ^ 20))) := by
  have hq : ‖q₁‖ < 1 := by norm_num [norm_div]
  have h := phi_sq_two_mul_phi_sq_five_eisenstein q₁ hq
  have h' := phi_sq_mul_phi_sq_ten_eisenstein q₁ hq
  linear_combination h' - h

end MathlibExtTest.NumberTheory.QuaternaryQuadraticFormsPhiSqTwoMulPhiSqFiveEisenstein
