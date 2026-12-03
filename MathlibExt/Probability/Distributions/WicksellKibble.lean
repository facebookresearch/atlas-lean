/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The ratio of two correlated gamma variables

For a Wicksell–Kibble pair with common shape `α`, rates `p, q` and correlation `ρ`, the
ratio is **the first coordinate divided by the sum**, not the first divided by the second.
Its density depends on the rates through `θ = p / q`. At `ρ = 0` the ratio formula extends
continuously, although the Bessel expression for the joint density is singular there.

Source: L. Weinhold et al., BMC Bioinformatics 17 (2016), 480, Propositions 1–2,
Eqs. (6), (9)–(10), https://doi.org/10.1186/s12859-016-1347-4.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory.WicksellKibble

@[expose] public noncomputable section

/-- Joint density on the positive quadrant, with common shape `α`, rates `p, q` and
`0 < ρ < 1`. The sum is the defining series of the modified Bessel function `I_{α-1}`,
with half-argument `z`. In particular the order need not be an integer. -/
def jointPDF (α p q ρ : ℝ) (x : ℝ × ℝ) : ℝ≥0∞ :=
  if 0 < x.1 ∧ 0 < x.2 then
    let z := Real.sqrt (ρ * p * q * x.1 * x.2) / (1 - ρ)
    ENNReal.ofReal ((p * q) ^ α / ((1 - ρ) * Real.Gamma α) *
      (x.1 * x.2 / (ρ * p * q)) ^ ((α - 1) / 2) *
      Real.exp (-(p * x.1 + q * x.2) / (1 - ρ)) *
      ∑' k : ℕ, z ^ (2 * (k : ℝ) + α - 1) / ((k.factorial : ℝ) * Real.Gamma (k + α)))
  else 0

/-- Density of the ratio in terms of the first-to-second rate ratio `θ`. The chosen
representative vanishes off `(0,1)`, including at both endpoints. -/
def ratioPDFReal (α θ ρ b : ℝ) : ℝ :=
  if 0 < b ∧ b < 1 then
    let w := b * (1 - b)
    let l := θ * b + (1 - b)
    1 / beta α α * (θ * (1 - ρ)) ^ α * w ^ (α - 1) * l /
      (l ^ 2 - 4 * ρ * θ * w) ^ (α + 1 / 2)
  else 0

/-- The discriminant stays strictly positive even at the endpoints. In the interior it is
`(θb - (1-b))² + 4(1-ρ)θb(1-b)`; at the endpoints it is `1` and `θ²`. -/
theorem ratioDiscriminant_pos {θ ρ b : ℝ} (hθ : 0 < θ) (hρ : ρ < 1) (hb : b ∈ Icc 0 1) :
    0 < (θ * b + (1 - b)) ^ 2 - 4 * ρ * θ * (b * (1 - b)) := by
  rcases eq_or_lt_of_le hb.1 with rfl | h₀
  · norm_num
  rcases eq_or_lt_of_le hb.2 with rfl | h₁
  · simpa using sq_pos_of_pos hθ
  have hp := mul_pos (mul_pos (mul_pos (show 0 < (4 : ℝ) by norm_num) (sub_pos.mpr hρ)) hθ)
    (mul_pos h₀ (sub_pos.mpr h₁))
  nlinarith [sq_nonneg (θ * b - (1 - b))]

/-- The density is strictly positive on the open unit interval and zero elsewhere. -/
theorem ratioPDFReal_pos_iff {α θ ρ b : ℝ} (hα : 0 < α) (hθ : 0 < θ) (hρ : ρ < 1) :
    0 < ratioPDFReal α θ ρ b ↔ b ∈ Ioo 0 1 := by
  by_cases hb : b ∈ Ioo 0 1
  · rw [ratioPDFReal, ite_eq_left (show 0 < b ∧ b < 1 from hb)]
    have hb' := sub_pos.mpr hb.2
    have hb₀ := hb.1
    have hd := ratioDiscriminant_pos hθ hρ (Ioo_subset_Icc_self hb)
    have hp := beta_pos hα hα
    have hr := sub_pos.mpr hρ
    exact iff_of_true (by dsimp; positivity) hb
  · simp [ratioPDFReal, ite_eq_right (show ¬ (0 < b ∧ b < 1) from hb), hb]

/-- The rate-ratio parametrization equals the two-rate formula of Eq. (9), with
`L(b) = p b + q (1-b)` and normalizing prefactor `Γ(2α) / Γ(α)²`. -/
theorem ratioPDFReal_eq_rates {α p q ρ b : ℝ} (hp : 0 < p) (hq : 0 < q) (hρ : ρ < 1)
    (hb : b ∈ Ioo 0 1) :
    ratioPDFReal α (p / q) ρ b =
      let l := p * b + q * (1 - b)
      let w := b * (1 - b)
      Real.Gamma (2 * α) / Real.Gamma α ^ 2 * (p * q) ^ α * (1 - ρ) ^ α * w ^ (α - 1) * l /
        (l ^ 2 - 4 * ρ * p * q * w) ^ (α + 1 / 2) := by
  let θ := p / q
  let w := b * (1 - b)
  let l := θ * b + (1 - b)
  let d := l ^ 2 - 4 * ρ * θ * w
  have hθ : 0 < θ := div_pos hp hq
  have hd : 0 < d := ratioDiscriminant_pos hθ hρ (Ioo_subset_Icc_self hb)
  have hpq : p * q = q ^ 2 * θ := by dsimp [θ]; field_simp
  have hl : p * b + q * (1 - b) = q * l := by dsimp [l, θ]; field_simp
  have hdisc : (p * b + q * (1 - b)) ^ 2 - 4 * ρ * p * q * w = q ^ 2 * d := by
    rw [hl, show 4 * ρ * p * q = 4 * ρ * (p * q) by ring, hpq]; unfold d; ring
  have hc : 1 / beta α α = Real.Gamma (2 * α) / Real.Gamma α ^ 2 := by
    rw [two_mul]
    simp [beta, sq, div_eq_mul_inv, mul_comm]
  rw [ratioPDFReal, ite_eq_left (show 0 < b ∧ b < 1 from hb)]
  change 1 / beta α α * (θ * (1 - ρ)) ^ α * w ^ (α - 1) * l / d ^ (α + 1 / 2) =
    _ * (p * q) ^ α * (1 - ρ) ^ α * w ^ (α - 1) * (p * b + q * (1 - b)) / _
  rw [← hc, hdisc, hpq, hl, Real.mul_rpow hθ.le (sub_nonneg.mpr hρ.le),
    Real.mul_rpow (sq_nonneg q) hθ.le, Real.mul_rpow (sq_nonneg q) hd.le,
    Real.rpow_add (sq_pos_of_pos hq), ← Real.sqrt_eq_rpow, Real.sqrt_sq hq.le]
  field_simp [hq.ne', (Real.rpow_pos_of_pos (sq_pos_of_pos hq) α).ne']

/-- At zero correlation the expression is the independent, common-shape gamma ratio
formula. The factor `θ ^ α` tilts the symmetric beta density when the rates differ. -/
theorem ratioPDFReal_zero_corr {θ b : ℝ} (α : ℝ) (hθ : 0 < θ) (hb : b ∈ Ioo 0 1) :
    ratioPDFReal α θ 0 b = betaPDFReal α α b * θ ^ α /
      (θ * b + (1 - b)) ^ (2 * α) := by
  let l := θ * b + (1 - b)
  have hl : 0 < l := add_pos (mul_pos hθ hb.1) (sub_pos.mpr hb.2)
  have hd : (l ^ 2) ^ (α + 1 / 2 : ℝ) = l ^ (2 * α) * l := by
    rw [← Real.rpow_natCast l 2, ← Real.rpow_mul hl.le]
    norm_num1
    rw [show 2 * (α + 1 / 2) = 2 * α + 1 by ring, Real.rpow_add_one hl.ne']
  simp only [ratioPDFReal, betaPDFReal, ite_eq_left (show 0 < b ∧ b < 1 from hb), sub_zero,
    mul_one, mul_zero, zero_mul, Real.mul_rpow hb.1.le (sub_nonneg.mpr hb.2.le)]
  change _ * l / (l ^ 2) ^ (α + 1 / 2 : ℝ) = _ / l ^ (2 * α)
  rw [hd]
  field_simp [hl.ne', (Real.rpow_pos_of_pos hl (2 * α)).ne']

/-- With equal rates, independence recovers the symmetric beta density at every point,
including the zero-valued endpoint representatives. -/
theorem ratioPDFReal_one_zero (α b : ℝ) : ratioPDFReal α 1 0 b = betaPDFReal α α b := by
  by_cases hb : b ∈ Ioo 0 1
  · rw [ratioPDFReal_zero_corr α zero_lt_one hb]
    simp
  · simp [ratioPDFReal, betaPDFReal, ite_eq_right (show ¬ (0 < b ∧ b < 1) from hb)]

/-- The right-hand limit at zero correlation is the independent ratio density. This
is pointwise convergence of the ratio formula, not substitution into the joint PDF. -/
theorem tendsto_ratioPDFReal_zero_corr {θ : ℝ} (α b : ℝ) (hθ : 0 < θ) :
    Tendsto (fun ρ ↦ ratioPDFReal α θ ρ b) (𝓝[>] 0) (𝓝 (ratioPDFReal α θ 0 b)) := by
  apply ContinuousAt.continuousWithinAt
  by_cases hb : b ∈ Ioo 0 1
  · have hd := ratioDiscriminant_pos (ρ := 0) hθ zero_lt_one (Ioo_subset_Icc_self hb)
    have hn : ContinuousAt (fun r : ℝ ↦ (θ * (1 - r)) ^ α) 0 :=
      ContinuousAt.rpow_const (by fun_prop) (Or.inl (by simpa using hθ.ne'))
    have hden : ContinuousAt (fun r : ℝ ↦ ((θ * b + (1 - b)) ^ 2 -
        4 * r * θ * (b * (1 - b))) ^ (α + 1 / 2)) 0 :=
      ContinuousAt.rpow_const (by fun_prop) (Or.inl hd.ne')
    simp only [ratioPDFReal, ite_eq_left (show 0 < b ∧ b < 1 from hb)]
    exact (((continuousAt_const.mul hn).mul continuousAt_const).mul continuousAt_const).div
      hden (Real.rpow_pos_of_pos hd _).ne'
  · simp only [ratioPDFReal, ite_eq_right (show ¬ (0 < b ∧ b < 1) from hb)]
    exact continuousAt_const

end

end ProbabilityTheory.WicksellKibble
