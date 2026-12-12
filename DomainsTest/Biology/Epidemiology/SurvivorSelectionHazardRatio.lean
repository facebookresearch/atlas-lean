/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SurvivorSelectionHazardRatio

/-! Tests of the structural causal model with frailty and effect modification: a non-vacuity
witness with unit hazards, no frailty, no modifier and a uniform noise on `[0, 1]`, in which the
cumulative hazard at time `t` is `t` and the causal hazard ratio of every level is `1`. -/

open MeasureTheory ProbabilityTheory Set
open Domains.Biology.Epidemiology.SurvivorSelectionHazardRatio

namespace DomainsTest.Biology.Epidemiology.SurvivorSelectionHazardRatio

/-- The model with unit hazards on the uniform probability space `[0, 1]`: the noise is the
identity, the frailty, the modifier and the exposure are constant, and `f₀ = f₁ = 1`. -/
noncomputable def unitModel : FrailtySCM (volume[|Icc (0 : ℝ) 1]) ℝ ℝ ℝ where
  frailty := fun _ => 0
  modifier := fun _ => 0
  noise := id
  exposure := fun _ => 0
  baseline := fun _ _ => 1
  effect := fun _ _ _ => 1
  measurable_frailty := measurable_const
  measurable_modifier := measurable_const
  measurable_noise := measurable_id
  measurable_exposure := measurable_const
  measurable_baseline := measurable_const
  measurable_effect := fun _ => measurable_const
  baseline_nonneg := fun _ _ => zero_le_one
  effect_nonneg := fun _ _ _ => zero_le_one
  effect_zero := fun _ _ => rfl
  intervalIntegrable_hazard := fun _ _ _ _ _ => by simp
  noise_isUniform := HasLaw.id
  indepFun_latent_noise := indepFun_const_left _ _

-- With unit hazards, the cumulative hazard at time `t` is `t`.
example (a t ω : ℝ) : unitModel.cumulativeHazard a t ω = t := by
  simp [FrailtySCM.cumulativeHazard, FrailtySCM.individualHazard, unitModel]

/-- The uniform law on `[0, 1]` is a probability measure. -/
instance : IsProbabilityMeasure (volume[|Icc (0 : ℝ) 1]) :=
  cond_isProbabilityMeasure_of_finite (by simp) (by simp)

-- Every exposure level has causal hazard ratio `1`.
example (a t : ℝ) : unitModel.causalHazardRatio a t = 1 := by
  simp [FrailtySCM.causalHazardRatio, FrailtySCM.individualHazard, unitModel]

end DomainsTest.Biology.Epidemiology.SurvivorSelectionHazardRatio
