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
* the disease-free state `(1, 0, 0)` is a solution.
-/

open Domains.Biology.Epidemiology.SeasonallyForcedSIR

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

end DomainsTest.Biology.Epidemiology.SeasonallyForcedSIR
