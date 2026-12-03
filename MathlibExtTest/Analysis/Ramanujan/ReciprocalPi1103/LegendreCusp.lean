/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.Cusp
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the `₂F₁(1/4, 3/4; ·; ·)` API of `ReciprocalPi1103.Legendre` and `.Cusp`

Every statement below is phrased with Mathlib's `ordinaryHypergeometric` (`₂F₁`),
`ordinaryHypergeometricCoefficient` and `Real.Gamma`.
-/

namespace MathlibExtTest.Analysis.Ramanujan

open MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

open Filter Topology Real

namespace ReciprocalPi1103Test

/-! ### Coefficients and series -/

example : Legendre14.a = ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 := rfl

example : Legendre14.F = ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 := rfl

example : ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 1 = 3 / 16 := by
  change Legendre14.a 1 = 3 / 16
  norm_num [Legendre14.a, ordinaryHypergeometricCoefficient]

/-- The three-term recurrence of the coefficients. -/
example (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 * ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 (n + 1) =
      ((n : ℝ) ^ 2 + n + 3 / 16) * ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 n :=
  Legendre14.a_rec n

/-- `₂F₁(1/4, 3/4; 1; x)` as an explicit power series. -/
example (x : ℝ) :
    ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 x =
      ∑' n : ℕ, ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 n * x ^ n :=
  Legendre14.F_eq_tsum x

/-- The product form `(1/4)ₙ (3/4)ₙ / (n!)²` of the coefficients. -/
example (n : ℕ) :
    ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 4) 1 n =
      (∏ j ∈ Finset.range n, ((1 / 4 : ℝ) + j)) * (∏ j ∈ Finset.range n, ((3 / 4 : ℝ) + j)) /
        ((Nat.factorial n : ℝ) ^ 2) :=
  Legendre14.a_eq_prod n

/-! ### Legendre's relation -/

example {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x * (1 - x) * (₂F₁ (1 / 4 : ℝ) (3 / 4) 1 x * deriv (₂F₁ (1 / 4 : ℝ) (3 / 4) 1) (1 - x) +
      ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 (1 - x) * deriv (₂F₁ (1 / 4 : ℝ) (3 / 4) 1) x) =
      1 / (√2 * π) :=
  Legendre14.legendre_relation_ordinaryHypergeometric hx0 hx1

/-- At the self-dual point `x = 1/2`: `F(1/2) F'(1/2) = √2 / π`. -/
example : ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 (1 / 2) * deriv (₂F₁ (1 / 4 : ℝ) (3 / 4) 1) (1 / 2) =
    √2 / π := by
  have h := Legendre14.legendre_relation_ordinaryHypergeometric (x := 1 / 2)
    (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : (0 : ℝ) < √2 := by positivity
  have hp : (0 : ℝ) < π := Real.pi_pos
  generalize ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 (1 / 2 : ℝ) *
    deriv (₂F₁ (1 / 4 : ℝ) (3 / 4) 1) (1 / 2 : ℝ) = A at h ⊢
  rw [eq_div_iff hp.ne']
  field_simp at h
  have h3 : (A * π - √2) * √2 = 0 := by linear_combination h / 2 - h2
  rcases mul_eq_zero.mp h3 with h4 | h4
  · linarith
  · exact absurd h4 hs.ne'

/-! ### Gauss's summation theorem -/

example {c : ℝ} (hc : 1 < c) :
    ₂F₁ (1 / 4 : ℝ) (3 / 4) c (1 : ℝ) =
      Real.Gamma c * Real.Gamma (c - 1) / (Real.Gamma (c - 1 / 4) * Real.Gamma (c - 3 / 4)) :=
  Legendre14.G_eq hc

/-- `₂F₁(1/4, 3/4; 2; 1) = 16 / (3 √2 π)`. -/
example : ₂F₁ (1 / 4 : ℝ) (3 / 4) 2 (1 : ℝ) = 16 / (3 * √2 * π) := by
  rw [Legendre14.G_eq (by norm_num)]
  have h74 : Real.Gamma (2 - 1 / 4) = 3 / 4 * Real.Gamma (3 / 4) := by
    rw [show (2 : ℝ) - 1 / 4 = 3 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have h54 : Real.Gamma (2 - 3 / 4) = 1 / 4 * Real.Gamma (1 / 4) := by
    rw [show (2 : ℝ) - 3 / 4 = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hrefl : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = √2 * π := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 4)
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show π * (1 / 4) = π / 4 by ring,
      Real.sin_pi_div_four] at h
    rw [h]
    have hs : (√2 : ℝ) ≠ 0 := by positivity
    have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith [h2]
  rw [h74, h54, show (2 : ℝ) - 1 = 1 by norm_num, Real.Gamma_one, Real.Gamma_two]
  have hp : (0 : ℝ) < π := Real.pi_pos
  have hs : (0 : ℝ) < √2 := by positivity
  rw [show 3 / 4 * Real.Gamma (3 / 4) * (1 / 4 * Real.Gamma (1 / 4)) =
    3 / 16 * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) by ring, hrefl]
  field_simp

/-! ### The cusp constant -/

example : Tendsto (fun x : ℝ => ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 (1 - x) / ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 x -
    (Real.log 64 - Real.log x) / (√2 * π)) (𝓝[>] 0) (𝓝 0) :=
  Legendre14.tendsto_cusp_ordinaryHypergeometric

/-- The ratio `₂F₁(1 - x) / ₂F₁(x)` tends to `+∞` as `x → 0⁺`. -/
example : Tendsto (fun x : ℝ => ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 (1 - x) / ₂F₁ (1 / 4 : ℝ) (3 / 4) 1 x)
    (𝓝[>] 0) atTop := by
  have hc := Legendre14.tendsto_cusp_ordinaryHypergeometric
  have hlog : Tendsto (fun x : ℝ => (Real.log 64 - Real.log x) / (√2 * π)) (𝓝[>] 0) atTop := by
    have hk : (0 : ℝ) < √2 * π := by positivity
    have h1 : Tendsto (fun x : ℝ => -Real.log x) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have h2 : Tendsto (fun x : ℝ => Real.log 64 - Real.log x) (𝓝[>] 0) atTop :=
      (tendsto_atTop_add_const_left _ (Real.log 64) h1).congr fun x => by ring
    exact h2.atTop_div_const hk
  have := hc.add_atTop hlog
  simpa using this

-- The duplication formula independently recovers the quarter-parameter connection constant.
example :
    2 * Complex.digamma 1 - Complex.digamma (1 / 4) - Complex.digamma (3 / 4) =
      6 * Complex.log 2 := by
  have hs : ∀ m : ℕ, 2 * (1 / 4 : ℂ) ≠ -(m : ℂ) := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  have hd := Complex.digamma_two_mul hs
  rw [show 2 * (1 / 4 : ℂ) = 1 / 2 by norm_num, show (1 / 4 : ℂ) + 1 / 2 = 3 / 4 by norm_num,
    Complex.digamma_one_half] at hd
  rw [Complex.digamma_one]
  linear_combination (2 : ℂ) * hd

end ReciprocalPi1103Test

end MathlibExtTest.Analysis.Ramanujan
