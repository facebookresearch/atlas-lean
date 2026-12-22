/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.TelomereBranching

/-!
# Tests for the telomere branching model

Witnesses for the declarations of `Domains.Biology.Ecology.TelomereBranching` with one chromosome,
the overhang `ω = 1`, the threshold `L_min = 1`, the telomerase probability
`q(i) = (1 / 2) ^ (i + 1)`, the added length of law `(δ₂ + δ₃) / 2` and the rates `b = 1`,
`s_a = d_a = d_na = 0`:

* the assumptions on the rates, the access of telomerase (`b_tel = 3`), the decay of `q` and the
  exponential moment of `μ_f` (for `λ₀ = 1`) hold, so that the hypotheses of the statements are
  satisfiable;
* the division operator and the generator of the mean semigroup act on constants as expected;
* an active cell with telomere lengths `(3, 3)` and a senescent cell with lengths `(0, 0)` are
  cell states, an active cell with lengths `(0, 0)` is not.
-/

open MeasureTheory Filter Topology
open Domains.Biology.Ecology.TelomereBranching

namespace DomainsTest.Biology.Ecology.TelomereBranching

/-- The parameters of the tests. -/
noncomputable def params : Params 1 where
  ω := 1
  Lmin := 1
  q := fun i => (1 / 2 : ℝ) ^ (i + 1)
  μf := (2⁻¹ : ENNReal) • Measure.dirac 2 + (2⁻¹ : ENNReal) • Measure.dirac 3
  b := fun _ => 1
  sa := fun _ => 0
  da := fun _ => 0
  dna := fun _ => 0
  ω_pos := one_pos
  ω_le_Lmin := le_rfl
  q_mem i := ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  μf_prob := ⟨by
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  rates_nonneg c := ⟨zero_le_one, le_rfl, le_rfl, le_rfl⟩

/-- The rates are bounded. -/
example : params.BoundedRates := ⟨1, fun c => by simp [params]⟩

/-- Telomerase can reach every length: `b_tel = 3`, `b > 0` and `0 < q < 1`. -/
example : params.Reachability := by
  refine ⟨⟨3, by simp [params], ?_, ?_⟩, fun c _ => by simp [params], fun i _ => ?_⟩
  · simp [params, Measure.dirac_apply']
  · simp [params, Measure.dirac_apply']
  · exact ⟨by simp [params], by
      simp only [params]
      exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩

/-- The probability of telomerase activity tends to `0`. -/
example : params.TelomeraseDecay := by
  have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  show Tendsto params.q atTop (𝓝 0)
  simpa [params, pow_succ] using this.mul_const (1 / 2 : ℝ)

/-- `μ_f` has an exponential moment of order `1`, and `1` exceeds
`(1 / ω) ln (‖b_a‖∞ / λ₀)` for `λ₀ = 1`: `‖b_a‖∞ = 1`. -/
example : params.ExponentialMoment 1 := by
  refine ⟨1, one_pos, ?_, ?_⟩
  · have : params.b '' {c | params.Lmin ≤ Params.minLen c} = {1} := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, params, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨fun _ => (1, 1), by simp [Params.minLen], h.symm⟩⟩
    rw [this]
    simp [params]
  · have h2 : ∀ n : ℕ, (ENNReal.ofReal (Real.exp (1 * n))) < ⊤ := fun n => ENNReal.ofReal_lt_top
    simp only [params, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
    exact ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top (by simp) (h2 2), ENNReal.mul_lt_top (by simp) (h2 3)⟩

/-- The division operator maps a constant to twice the constant, and the generator at an active
cell to `(b - d_a)` times it. -/
example (c : Config 1) : params.divide (fun _ => 1) c = 2 ∧
    params.meanGenerator (fun _ => 1) (c, Phase.active) = params.b c - params.da c := by
  refine ⟨by simpa using params.divide_const 1 c, ?_⟩
  simpa using params.meanGenerator_const_active 1 c

/-- An active cell with the lengths `(3, 3)` is a cell state. -/
example : ((fun _ => (3, 3)), Phase.active) ∈ params.E := by
  simp [Params.E, Params.minLen, params]

/-- A senescent cell with the lengths `(0, 0)` is a cell state. -/
example : ((fun _ => (0, 0)), Phase.senescent) ∈ params.E := by
  simp [Params.E]

/-- An active cell with the lengths `(0, 0)` is not a cell state. -/
example : ((fun _ => (0, 0)), Phase.active) ∉ params.E := by
  simp [Params.E, Params.minLen, params]

end DomainsTest.Biology.Ecology.TelomereBranching
