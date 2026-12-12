/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SeasonallyForcedSIR

/-!
# Tests for the periodically forced SIR model

Witnesses for the declarations of `Domains.Biology.Epidemiology.SeasonallyForcedSIR` with a
constant contact rate `β = b > 0` (a `T`-periodic function for every `T`) and `μ = γ = 1`, `T = 1`:

* the parameters are in their ranges, the mean contact rate is `b` and `R₀ = b / 2`;
* for `b = 3`, `R₀ = 3 / 2 > 1`, and `b = 2` gives `R₀ = 1`;
* the disease-free state `(1, 0, 0)` is a solution, and for `β = 3` so is the endemic equilibrium
  `(S, I, R) = (2/3, 1/6, 1/6)`;
* the contact rate `β(t) = 2 + cos (2 π t)`, `T = 1`, is in the ranges of the parameters.
-/

open Real Domains.Biology.Epidemiology.SeasonallyForcedSIR

namespace DomainsTest.Biology.Epidemiology.SeasonallyForcedSIR

/-- The parameters `μ = γ = 1`, `T = 1` and the constant contact rate `b`. -/
def params (b : ℝ) : Params := ⟨1, 1, 1, fun _ => b⟩

example {b : ℝ} (hb : 0 < b) : (params b).IsValid where
  μ_pos := one_pos
  γ_pos := one_pos
  T_pos := one_pos
  β_continuous := continuous_const
  β_pos _ := hb
  β_periodic _ := rfl

example (b : ℝ) : (params b).meanContactRate = b := by
  simp [Params.meanContactRate, params]

example : (params 3).R₀ = 3 / 2 := by
  norm_num [Params.R₀, Params.meanContactRate, params]

example : (params 2).R₀ = 1 := by
  norm_num [Params.R₀, Params.meanContactRate, params]

example {b : ℝ} (hb : 0 < b) : 0 < (params b).R₀ :=
  Params.R₀_pos
    { μ_pos := one_pos, γ_pos := one_pos, T_pos := one_pos, β_continuous := continuous_const,
      β_pos := fun _ => hb, β_periodic := fun _ => rfl }

example (b : ℝ) : (params b).IsSolution (fun _ => 1) (fun _ => 0) (fun _ => 0) :=
  Params.isSolution_diseaseFree _

/-- For `β = 3` and `μ = γ = 1`, the endemic equilibrium `(2/3, 1/6, 1/6)` is a solution. -/
example : (params 3).IsSolution (fun _ => 2 / 3) (fun _ => 1 / 6) (fun _ => 1 / 6) := by
  refine ⟨continuousOn_const, continuousOn_const, continuousOn_const, fun t _ => ?_⟩
  refine ⟨?_, ?_, ?_⟩ <;> convert hasDerivWithinAt_const t _ _ using 1 <;> norm_num [params]

/-- The seasonal contact rate `β(t) = 2 + cos (2 π t)` with `μ = γ = T = 1`. -/
noncomputable def seasonal : Params := ⟨1, 1, 1, fun t => 2 + cos (2 * π * t)⟩

example : seasonal.IsValid where
  μ_pos := one_pos
  γ_pos := one_pos
  T_pos := one_pos
  β_continuous := by unfold seasonal; fun_prop
  β_pos t := by
    have := Real.neg_one_le_cos (2 * π * t)
    simp only [seasonal]
    linarith
  β_periodic t := by
    simp only [seasonal, mul_add, mul_one, Real.cos_add_two_pi]

end DomainsTest.Biology.Epidemiology.SeasonallyForcedSIR
