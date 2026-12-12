/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.EpidemicCoalescent
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Tests for the coalescent rate under SIR epidemic dynamics: numerical values of the pair
count, the exact and large-prevalence coalescence rates and the effective population size, the
ratio between the two rates, and a non-vacuity witness for the bundled theorem. -/

open Real

namespace DomainsTest.Biology.Epidemiology.EpidemicCoalescent

open Domains.Biology.Epidemiology.EpidemicCoalescent
open MathlibExt.Biology.Epidemiology.SIR (IsSolution)

/-- `C(4, 2) = 6` and `C(2, 2) = 1`. -/
theorem pairCount_values : pairCount 4 = 6 ∧ pairCount 2 = 1 := by
  norm_num [pairCount]

/-- With incidence `10`, three lineages and prevalence `5`, the coalescence rate is
`10 · C(3,2) / C(5,2) = 10 · 3 / 10 = 3`. -/
theorem coalescenceRate_value : coalescenceRate 10 3 5 = 3 := by
  norm_num [coalescenceRate, pairCount]

/-- The large-prevalence rate at the same values is `C(3,2) · 2 · 10 / 25 = 12/5`, strictly
below the exact rate `3`. -/
theorem approxCoalescenceRate_value : approxCoalescenceRate 10 3 5 = 12 / 5 := by
  norm_num [approxCoalescenceRate, pairCount]

/-- The two rates differ by the factor `I / (I - 1) = 5 / 4`, as
`coalescenceRate_eq_approx_mul` gives. -/
theorem coalescenceRate_div_approx_value :
    coalescenceRate 10 3 5 / approxCoalescenceRate 10 3 5 = 5 / 4 := by
  rw [coalescenceRate_value, approxCoalescenceRate_value]
  norm_num

/-- At transmission rate `2`, susceptible fraction `1/2` and prevalence `10`, the effective
population size is `10 / (2 · 2 · 1/2) = 5`. -/
theorem effectivePopulationSize_value : effectivePopulationSize 2 (1 / 2) 10 = 5 := by
  norm_num [effectivePopulationSize]

/-- The SIR rate at those values is the Kingman rate `C(3,2) / 5 = 3/5` of that effective size,
the instance of `approxCoalescenceRate_sir_eq_kingman` at `β = 2`, `S = 1/2`, `I = 10`. -/
theorem approxCoalescenceRate_sir_value :
    approxCoalescenceRate (2 * (1 / 2) * 10) 3 10 = 3 / 5 ∧
      pairCount 3 / effectivePopulationSize 2 (1 / 2) 10 = 3 / 5 := by
  constructor
  · norm_num [approxCoalescenceRate, pairCount]
  · norm_num [effectivePopulationSize, pairCount]

/-- **Non-vacuity witness.** The decaying solution `S = 1`, `I(t) = e^{-t}`,
`R(t) = 1 - e^{-t}` of the SIR system with `β = 0`, `γ = 1`, `N = 1`. -/
theorem isSolution_decay :
    IsSolution 0 1 1 (fun _ => 1) (fun t => exp (-t)) (fun t => 1 - exp (-t)) where
  hasDerivAt_susceptible t _ := by simpa using hasDerivAt_const t (1 : ℝ)
  hasDerivAt_infected t _ := by simpa using (hasDerivAt_neg t).exp
  hasDerivAt_removed t _ := by simpa using ((hasDerivAt_neg t).exp).const_sub 1

/-- `hasDerivAt_susceptible_unit` on that witness: with `β = 0` the incidence `β S I` vanishes,
so the susceptible fraction has zero derivative. -/
theorem hasDerivAt_susceptible_unit_decay :
    HasDerivAt (fun _ : ℝ => (1 : ℝ)) (-(0 * (1 : ℝ) * exp (-(0 : ℝ)))) 0 :=
  hasDerivAt_susceptible_unit isSolution_decay le_rfl

end DomainsTest.Biology.Epidemiology.EpidemicCoalescent
