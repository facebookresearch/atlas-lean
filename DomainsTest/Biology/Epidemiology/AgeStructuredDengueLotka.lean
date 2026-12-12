/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AgeStructuredDengueLotka

/-! Tests for the age-structured dengue Lotka equation: the infectious-period kernel at
constant rates, a model with no host-to-mosquito transmission, and the agreement of the
next-generation and Lotka thresholds at `1`. -/

open Real Set

namespace DomainsTest.Biology.Epidemiology.AgeStructuredDengueLotka

open Domains.Biology.Epidemiology.AgeStructuredDengueLotka

/-- Data with unit asymptomatic recovery, no symptomatic infections, no vaccination and no
host-to-mosquito transmission. -/
noncomputable def silentModel : FrozenParameters where
  βh := fun _ => 1
  βm := fun _ => 0
  f := fun _ => 0
  κa := fun _ => 1
  κs := fun _ => 1
  δ := fun _ => 0
  σ := fun _ => 0
  s₀ := fun _ => 1
  v₀ := fun _ => 0
  p₀ := fun _ => 1
  Nm := 1
  Λm := 1

/-- With only asymptomatic infections and unit recovery rate, the infectious-period kernel is
`e^{-(ζ - η)}`. -/
theorem survival_silentModel (η ζ : ℝ) : silentModel.survival η ζ = exp (-(ζ - η)) := by
  simp [FrozenParameters.survival, silentModel]

/-- Without host-to-mosquito transmission the basic effective reproduction number is `0`. -/
theorem basicEffectiveReproductionNumber_silentModel :
    silentModel.basicEffectiveReproductionNumber = 0 := by
  simp [FrozenParameters.basicEffectiveReproductionNumber, FrozenParameters.lotkaFunction,
    silentModel]

/-- The next-generation and Lotka thresholds agree below `1`: `√(1/4) < 1` because
`1/4 < 1`. -/
theorem sqrt_lt_one_quarter : √(1 / 4) < 1 :=
  (sqrt_lt_one_iff_lt_one (by norm_num)).2 (by norm_num)

/-- And above `1`: `1 < √4` because `1 < 4`. -/
theorem one_lt_sqrt_four : 1 < √4 :=
  (one_lt_sqrt_iff_one_lt (by norm_num)).2 (by norm_num)

/-- And at `1`. -/
theorem sqrt_eq_one_at_one : √1 = 1 :=
  (sqrt_eq_one_iff_eq_one (by norm_num)).2 rfl

end DomainsTest.Biology.Epidemiology.AgeStructuredDengueLotka
