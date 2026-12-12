/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.CulledFrequencyTwoType
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Tests for the culled frequency process: a neutral model with constant interaction terms,
the values of the diffusion coefficient, the frequency jump, and the vanishing of the
coefficient `θ_k` beyond the largest degree. -/

open MeasureTheory Set

namespace DomainsTest.Biology.PopulationGenetics.CulledFrequencyTwoType

open Domains.Biology.PopulationGenetics.CulledFrequencyTwoType

/-- A neutral model: no immigration, no interaction, unit Gaussian branching coefficients and
no jumps. -/
noncomputable def neutralModel : Model where
  η₁ := 0
  η₂ := 0
  b := fun _ _ _ => 0
  c₁ := 1
  c₂ := 1
  μ₁ := 0
  μ₂ := 0
  ν := 0

/-- Its diffusion coefficient at total mass `z` is the Wright–Fisher one, `2r(1-r)/z`. -/
theorem diffusionCoeff_neutral (z r : ℝ) :
    neutralModel.diffusionCoeff z r = 2 * r * (1 - r) / z := by
  rw [Model.diffusionCoeff]
  simp only [neutralModel]
  ring_nf

/-- At `r = 1/2` and `z = 1` it is `1/2`. -/
theorem diffusionCoeff_neutral_half : neutralModel.diffusionCoeff 1 (1 / 2) = 1 / 2 := by
  rw [diffusionCoeff_neutral]
  norm_num

/-- The diffusion coefficient vanishes at both ends of the unit interval. -/
theorem diffusionCoeff_ends (z : ℝ) :
    neutralModel.diffusionCoeff z 0 = 0 ∧ neutralModel.diffusionCoeff z 1 = 0 :=
  diffusionCoeff_eq_zero neutralModel z

/-- A reproduction event producing only type-`1` mass raises the frequency,
`r ↦ r + (1 - r)u₁`. -/
theorem freqJump_type_one (r u : ℝ) : Model.freqJump r (u, 0) = r + (1 - r) * u := by
  simp [Model.freqJump]

/-- A reproduction event producing only type-`2` mass lowers it. -/
theorem freqJump_type_two (r u : ℝ) : Model.freqJump r (0, u) = r - r * u := by
  simp [Model.freqJump]

/-- **The generator against the duality rates at `n = 2`.** For the neutral model the
generator of `r ↦ r²` is `2r(1-r)/z`, which is exactly `rateDown` from `2` to `1` times
`r¹ - r²`: the duality relation at the first nontrivial moment.

Source: I. Nuñez and J. L. Pérez, *XIV Symposium on Probability and Stochastic Processes*,
Springer (2025), 241–275, Sections 3 and 4 (numbering of arXiv:2406.04255v1). -/
theorem freqGenerator_sq_neutral (z r : ℝ) :
    freqGenerator neutralModel z (fun y => y ^ 2) r = 2 * r * (1 - r) / z := by
  have h1 : deriv (fun y : ℝ => y ^ 2) = fun y => 2 * y := by
    funext y
    simpa using (hasDerivAt_pow 2 y).deriv
  have h2 : deriv (fun y : ℝ => 2 * y) r = 2 := by
    rw [deriv_const_mul _ (differentiable_id.differentiableAt)]
    simp
  simp only [freqGenerator, h1, neutralModel, interactionDrift,
    selectionDrift, Model.diffusionCoeff, freqImage, Measure.map_zero,
    integral_zero_measure]
  rw [h2]
  ring

/-- The same value is the rate from `2` to `1` times the moment difference. -/
theorem freqGenerator_sq_eq_rateDown (z r : ℝ) :
    freqGenerator neutralModel z (fun y => y ^ 2) r =
      rateDown neutralModel (fun _ _ _ => 0) z 2 1 * (r ^ 1 - r ^ 2) := by
  rw [freqGenerator_sq_neutral]
  simp only [rateDown, neutralModel, lam, freqImage, Measure.map_zero, integral_zero_measure]
  norm_num
  ring

/-- With constant interaction terms (all degrees `0`), `θ_k` vanishes for `k ≥ 1`. -/
theorem theta_eq_zero_const (a : Fin 2 → Fin 2 → ℕ → ℝ) (z : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    theta a (fun _ _ => 0) z k = 0 :=
  theta_eq_zero_of_lt a (fun _ _ => 0) z (by omega) (by omega) (by omega) (by omega)

end DomainsTest.Biology.PopulationGenetics.CulledFrequencyTwoType
