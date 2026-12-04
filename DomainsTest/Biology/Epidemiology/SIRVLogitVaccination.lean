/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SIRVLogitVaccination

/-!
# Tests for the threshold dynamics of the SIRV model with logit vaccination decisions

Concrete values of `vaccProb`, `R0`, `dfe` and `field`; a forward solution (the constant one at
the disease-free equilibrium); and witnesses that the hypotheses of both thresholds of
`sirv_logit_threshold_dynamics` are satisfiable: for rationality `k = 0` (so `s ≡ 1/2`),
`R₀ = 2/5 < 1`, and `R₀ = 2 > 1` with the explicit endemic equilibrium `(2/5, 1/4, 1/4, 1/10)`;
for `k = 1`, `R₀ > 1` with the endemic equilibrium bracketed by `S₁* = 2/5` and
`1/5 < I₁* < 3/10`.
-/

open Real Set Filter
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.SIRVLogitVaccination

open Domains.Biology.Epidemiology.SIRVLogitVaccination

-- `A = 1`, `β = 1`, `d = r = 1`, `q = 1`, `α = 1`, `k = 0` and `ϕ = 1/2`: `R₀ = 2/5`.
noncomputable def lowParams : Params := ⟨1, 1, 1, 1, 1, 1, 0, 1 / 2⟩

-- The same with `β = 5`: `R₀ = 2`.
noncomputable def highParams : Params := ⟨1, 5, 1, 1, 1, 1, 0, 1 / 2⟩

-- The same as `highParams` with rationality `k = 1`.
noncomputable def rationalParams : Params := ⟨1, 5, 1, 1, 1, 1, 1, 1 / 2⟩

-- The explicit endemic equilibrium of `highParams`.
noncomputable def highEndemic : Fin 4 → ℝ := ![2 / 5, 1 / 4, 1 / 4, 1 / 10]

/-- With rationality `k = 0`, the smoothed best response is `1/2` at every payoff difference. -/
example (W : ℝ) : vaccProb 0 W = 1 / 2 := vaccProb_zero W

/-- At payoff difference `0`, the smoothed best response is `1/2` for every rationality. -/
example (k : ℝ) : vaccProb k 0 = 1 / 2 := by simp [vaccProb]

/-- For a positive payoff difference the smoothed best response tends to `1` as `k → ∞`. -/
example : Tendsto (fun k => vaccProb k 1) atTop (𝓝 1) := tendsto_vaccProb_of_pos one_pos

/-- `R₀ = 2/5` for `lowParams`. -/
example : R0 lowParams = 2 / 5 := by
  norm_num [R0, lowParams]

/-- `R₀ = 2` for `highParams`. -/
example : R0 highParams = 2 := by
  norm_num [R0, highParams]

/-- `R₀ > 1` for `rationalParams`: `R₀ = 10 / (5 - tanh (1/2))`. -/
example : 1 < R0 rationalParams := by
  have h1 := tanh_lt_one (1 / 2 : ℝ)
  have h2 := neg_one_lt_tanh (1 / 2 : ℝ)
  have hpos : 0 < (1 / 1 : ℝ) ^ (1 : ℝ) * (1 + 1) * (2 * 1 + 1 / 2 * (1 - tanh (1 * 1 / 2))) := by
    norm_num
    linarith
  simp only [R0, rationalParams]
  rw [lt_div_iff₀ hpos]
  norm_num
  linarith

/-- The disease-free equilibrium of `lowParams` is `(4/5, 0, 0, 1/5)`. -/
example : dfe lowParams = ![4 / 5, 0, 0, 1 / 5] := by
  ext i
  fin_cases i <;> norm_num [dfe, lowParams, vaccProb_zero]

/-- The constant path at the disease-free equilibrium is a forward solution. -/
example : IsSolution lowParams (fun _ => dfe lowParams) := fun t _ => by
  rw [field_dfe (by norm_num [lowParams]) (by norm_num [lowParams])]
  exact hasDerivAt_const t _

/-- `(2/5, 1/4, 1/4, 1/10)` is an equilibrium of `highParams`. -/
example : field highParams highEndemic = 0 := by
  ext i
  fin_cases i <;>
    norm_num [field, fieldAt, incidenceAt, payoffAt, total, highParams, highEndemic, vaccProb_zero]

/-- Theorem 1 for `lowParams` (`R₀ = 2/5 < 1`): the disease-free equilibrium is the only
equilibrium in `Γ`, and it is locally exponentially stable. -/
example : (∀ y ∈ region lowParams, field lowParams y = 0 → y = dfe lowParams) ∧
    ∃ δ C μ : ℝ, 0 < δ ∧ 0 < C ∧ 0 < μ ∧ ∀ x₀ : Fin 4 → ℝ, ‖x₀ - dfe lowParams‖ < δ →
      (∃ x, x 0 = x₀ ∧ IsSolution lowParams x) ∧
      ∀ x, IsSolution lowParams x → x 0 = x₀ → ∀ t, 0 ≤ t →
        ‖x t - dfe lowParams‖ ≤ C * exp (-(μ * t)) * ‖x₀ - dfe lowParams‖ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -, -⟩ :=
    sirv_logit_threshold_dynamics lowParams (by norm_num [lowParams]) (by norm_num [lowParams])
      (by norm_num [lowParams]) (by norm_num [lowParams]) (by norm_num [lowParams])
      (by norm_num [lowParams]) (by norm_num [lowParams]) (by norm_num [lowParams])
  exact h (by norm_num [R0, lowParams])

/-- Theorem 2 for `highParams` (`R₀ = 2 > 1`): its endemic equilibrium is
`(2/5, 1/4, 1/4, 1/10)`, and the disease-free equilibrium is unstable. -/
example : (∃ E ∈ region highParams, 0 < E 1 ∧ field highParams E = 0 ∧ E = highEndemic) ∧
    ∃ ε > 0, ∀ δ > 0, ∃ x, IsSolution highParams x ∧ x 0 ∈ region highParams ∧
      ‖x 0 - dfe highParams‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ ‖x t - dfe highParams‖ := by
  have hR : 1 < R0 highParams := by norm_num [R0, highParams]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hunst, hend⟩ :=
    sirv_logit_threshold_dynamics highParams (by norm_num [highParams]) (by norm_num [highParams])
      (by norm_num [highParams]) (by norm_num [highParams]) (by norm_num [highParams])
      (by norm_num [highParams]) (by norm_num [highParams]) (by norm_num [highParams])
  refine ⟨?_, hunst hR⟩
  obtain ⟨E, hΓ, hE1, hfE, huniq, -⟩ := hend hR
  have htot : total highEndemic = 1 := by norm_num [total, highEndemic]
  have hmem : highEndemic ∈ region highParams := by
    refine ⟨fun i => ?_, by norm_num [htot, highParams]⟩
    fin_cases i <;> norm_num [highEndemic]
  have hfield : field highParams highEndemic = 0 := by
    ext i
    fin_cases i <;>
      norm_num [field, fieldAt, incidenceAt, payoffAt, total, highParams, highEndemic,
        vaccProb_zero]
  exact ⟨E, hΓ, hE1, hfE, (huniq highEndemic hmem (by norm_num [highEndemic]) hfield).symm⟩

/-- Theorem 2 for `rationalParams` (`k = 1`): the endemic equilibrium has `S₁* = 2/5` and
`1/5 < I₁* < 3/10`. -/
example : ∃ E ∈ region rationalParams, field rationalParams E = 0 ∧ E 0 = 2 / 5 ∧
    1 / 5 < E 1 ∧ E 1 < 3 / 10 := by
  have hR : 1 < R0 rationalParams := by
    have h1 := tanh_lt_one (1 / 2 : ℝ)
    have h2 := neg_one_lt_tanh (1 / 2 : ℝ)
    have hpos : 0 < (1 / 1 : ℝ) ^ (1 : ℝ) * (1 + 1) *
        (2 * 1 + 1 / 2 * (1 - tanh (1 * 1 / 2))) := by
      norm_num
      linarith
    simp only [R0, rationalParams]
    rw [lt_div_iff₀ hpos]
    norm_num
    linarith
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hend⟩ :=
    sirv_logit_threshold_dynamics rationalParams (by norm_num [rationalParams])
      (by norm_num [rationalParams]) (by norm_num [rationalParams]) (by norm_num [rationalParams])
      (by norm_num [rationalParams]) (by norm_num [rationalParams]) (by norm_num [rationalParams])
      (by norm_num [rationalParams])
  obtain ⟨E, hΓ, hE1, hfE, -, -⟩ := hend hR
  have htot : total E = 1 := by
    rw [total_eq_of_field_eq_zero (by norm_num [rationalParams]) hfE]
    norm_num [rationalParams]
  have h0 : field rationalParams E 0 = 0 := by rw [hfE]; rfl
  have h1 : field rationalParams E 1 = 0 := by rw [hfE]; rfl
  rw [field_one_eq, htot] at h1
  have hE0 : E 0 = 2 / 5 := by
    have := (mul_eq_zero.1 h1).resolve_right hE1.ne'
    norm_num [rationalParams] at this
    linarith
  rw [field_zero_eq, htot] at h0
  have hσ0 := vaccProb_pos rationalParams.k (payoffAt rationalParams 1 E)
  have hσ1 := vaccProb_lt_one rationalParams.k (payoffAt rationalParams 1 E)
  simp only [incidenceAt, rationalParams, hE0, one_rpow, div_one] at h0 hσ0 hσ1
  refine ⟨E, hΓ, hfE, hE0, ?_, ?_⟩ <;> nlinarith

end DomainsTest.Biology.Epidemiology.SIRVLogitVaccination
