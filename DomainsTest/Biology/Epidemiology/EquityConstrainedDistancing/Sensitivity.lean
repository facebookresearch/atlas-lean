/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.EquityConstrainedDistancing.Sensitivity

/-!
# Tests for the sensitivity of the infection pressure to a deviating group

On the model with `r = 1`, `I₀ = 1/2`, `α = 1`, `[u_m, u_M] = [0, 1]`, `T = 1`, unit masses,
`G = (1, 2)` and no interaction benefits, starting from everyone at home (`u = 0`):

* a deviation of mass `0` changes nothing, a deviation of type `0` leaves type `1` alone, and a
  deviation of mass `1/2` to going out (`u = 1`) is an action distribution;
* the infection pressure has a right derivative along that deviation.
-/

open MeasureTheory Set

namespace DomainsTest.Biology.Epidemiology.EquityConstrainedDistancing.Sensitivity

open Domains.Biology.Epidemiology.EquityConstrainedDistancing Model

-- The model `r = 1`, `I₀ = 1/2`, `α = 1`, `[0, 1]`, `T = 1`, `n = 1`, `G = (1, 2)`, `s = 0`.
private noncomputable def M₁ : Model where
  r := 1
  I₀ := 1 / 2
  α := fun _ => 1
  um := 0
  uM := 1
  T := 1
  n := fun _ => 1
  G := ![1, 2]
  s := fun _ _ => 0
  r_pos := one_pos
  I₀_pos := by norm_num
  I₀_lt_one := by norm_num
  um_nonneg := le_rfl
  um_le_uM := zero_le_one
  T_nonneg := zero_le_one
  n_pos := fun _ => one_pos
  G_pos := by simp
  G_lt := by norm_num
  s_nonneg := fun _ _ => le_rfl

-- Everyone staying home.
private noncomputable def home : Fin 2 → Measure ℝ := fun _ => Measure.dirac 0

-- Staying home is an action distribution.
private theorem isActionDistribution_home : M₁.IsActionDistribution home := fun j => by
  refine ⟨by simp [home, M₁], ?_⟩
  rw [home, Measure.dirac_apply' _ measurableSet_Icc.compl]
  exact indicator_of_notMem (by simp [M₁]) _

-- Going out vanishes off `[0, 1]`.
private theorem dirac_one_compl : Measure.dirac (1 : ℝ) (Icc M₁.um M₁.uM)ᶜ = 0 := by
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
  exact indicator_of_notMem (by simp [M₁]) _

/-- A deviation of mass `0` changes nothing, and a deviation of type `0` leaves type `1` alone. -/
example (ν : Measure ℝ) (ε : ℝ) : M₁.deviate home 0 ν 0 = home ∧
    M₁.deviate home 0 ν ε 1 = home 1 :=
  ⟨deviate_zero, deviate_of_ne (by decide) ε⟩

/-- Half of type `0` going out is an action distribution. -/
example : M₁.IsActionDistribution (M₁.deviate home 0 (Measure.dirac 1) (1 / 2)) :=
  isActionDistribution_deviate isActionDistribution_home dirac_one_compl
    ⟨by norm_num, by norm_num [M₁]⟩

/-- The infection pressure has a right derivative along type `0` going out. -/
example : ∃ D, HasDerivWithinAt
    (fun ε => M₁.infectionPressure (M₁.deviate home 0 (Measure.dirac 1) ε)) D (Ici 0) 0 := by
  obtain ⟨φ, -, hφ⟩ := M₁.hasDerivWithinAt_infectionPressure_deviate isActionDistribution_home 0
  exact ⟨_, hφ _ dirac_one_compl⟩

end DomainsTest.Biology.Epidemiology.EquityConstrainedDistancing.Sensitivity
