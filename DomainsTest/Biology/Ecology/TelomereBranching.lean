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

* the assumptions on the rates, the access of telomerase (`b_tel = 3`) and the decay of `q` hold, so
  that the hypotheses of the statements are satisfiable;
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

/-- The probability of telomerase activity decreases to `0`. -/
example : params.TelomeraseDecay := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    simpa [params, pow_succ] using this.mul_const (1 / 2 : ℝ)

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
