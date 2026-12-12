/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.DemographicRedundancy
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests of demographic redundancy

Nondegenerate models exercise all three excess-mortality cases, normalization at positive
nonunit population, and the local mass-action counterexample.

Source: Florian Nill, "On the Redundancy of Birth and Death Rates in Homogeneous Epidemic
SIR Models", Fractal and Fractional 7 (2023), 313, Sections 2–4,
https://doi.org/10.3390/fractalfract7040313; arXiv:2302.04223, Sections 2–4,
https://doi.org/10.48550/arXiv.2302.04223.
-/

public section

namespace DomainsTest.Biology.Epidemiology.DemographicRedundancy

open WantedExt.Biology.DemographicRedundancyWanted

private noncomputable def sample (d : ℝ) : Params :=
  { α := ![1, 2], β := ![5, 2], γ := ![1, 1], δ := ![1, 1, 1],
    μ := ![1, 1, 1 + d], q := ![1 / 2, 1 / 2], pI := 1 / 2 }

private theorem sample_admissible (d : ℝ) (hd : 0 ≤ d) : (sample d).Admissible := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [sample]
  · intro i
    fin_cases i <;> norm_num [sample]
    exact add_nonneg (by norm_num) hd
  · norm_num [sample]
  · norm_num [sample]
  · norm_num [sample]

private theorem sample_growth (d : ℝ) : (sample d).netGrowth 0 = (sample d).netGrowth 1 := by
  rfl

private theorem sample_order (d : ℝ) : (sample d).shifted.β 1 < (sample d).shifted.β 0 := by
  norm_num [Params.shifted, Params.netGrowth, sample]

private theorem sample_state : PopulationState ![2, 3, 4] := by
  constructor
  · intro i
    fin_cases i <;> norm_num
  · norm_num [population, Fin.sum_univ_three]

/-- The model with excess mortality one has a constant-population representative with
transmission rates four and one. -/
theorem positive_transmission_case :
    let p : Params :=
      { α := ![1, 2], β := ![5, 2], γ := ![1, 1], δ := ![1, 1, 1],
        μ := ![1, 1, 1 + 1], q := ![1 / 2, 1 / 2], pI := 1 / 2 }
    ∃ r : Params, r.Admissible ∧ ConstantPopulation r ∧
      EquivalentFractionalDynamics p r ∧ r.β 0 = 4 ∧ r.β 1 = 1 := by
  change ∃ r : Params, r.Admissible ∧ ConstantPopulation r ∧
    EquivalentFractionalDynamics (sample 1) r ∧ r.β 0 = 4 ∧ r.β 1 = 1
  have h := (demographic_redundancy (sample 1) (sample_admissible 1 (by norm_num))
    (sample_growth 1)).2.2.2.2.2.2 (sample_order 1)
  obtain ⟨r, hR, _, _, _, _, hβ, _, hEq, hConst⟩ :=
    h.1 (by norm_num [Params.excessMortality, Params.netGrowth, sample])
  refine ⟨r, hR, hConst, hEq, ?_, ?_⟩
  · convert (hβ 0).1 using 1
    norm_num [Params.excessMortality, Params.netGrowth, sample]
  · convert (hβ 1).1 using 1
    norm_num [Params.excessMortality, Params.netGrowth, sample]

example : ∃ r : Params, SIRSRepresentative (sample 3) r 1 ∧
    0 < r.excessMortality ∧ population (r.field ![2, 3, 4]) = -4 ∧
    population (r.field ![2, 3, 4]) < 0 := by
  have h := (demographic_redundancy (sample 3) (sample_admissible 3 (by norm_num))
    (sample_growth 3)).2.2.2.2.2.2 (sample_order 3)
  obtain ⟨r, hS, hExcess, hDecrease⟩ :=
    h.2.1 (by norm_num [Params.excessMortality, Params.netGrowth, sample])
  have hS' : SIRSRepresentative (sample 3) r 1 := by
    convert hS using 1
    norm_num [Params.excessMortality, Params.netGrowth, sample]
  refine ⟨r, hS', hExcess, ?_, hDecrease _ sample_state (by norm_num)⟩
  simpa using hS'.2.2.2.2.2.2.2.2.2.2 _ sample_state

example : ∃ r : Params, SIRSRepresentative (sample 2) r 0 ∧ ConstantPopulation r ∧
    r.β 0 = 3 ∧ r.β 1 = 0 := by
  have h := (demographic_redundancy (sample 2) (sample_admissible 2 (by norm_num))
    (sample_growth 2)).2.2.2.2.2.2 (sample_order 2)
  obtain ⟨r, hS, hConst⟩ :=
    h.2.2 (by norm_num [Params.excessMortality, Params.netGrowth, sample])
  refine ⟨r, hS, hConst, ?_, ?_⟩
  · convert congr_fun hS.2.2.2.2.2.1 0 using 1
    norm_num [sample]
  · simpa [sample] using congr_fun hS.2.2.2.2.2.1 1

example : normalizedVelocity (sample 3).field ![2, 3, 4] =
    (sample 3).shifted.field ![2 / 9, 1 / 3, 4 / 9] ∧
    (sample 3).shifted.β 1 = -1 := by
  constructor
  · have h := (demographic_redundancy (sample 3) (sample_admissible 3 (by norm_num))
      (sample_growth 3)).2.2.2.1 _ sample_state
    have hFrac : fractions ![2, 3, 4] = (![2 / 9, 1 / 3, 4 / 9] : State 3) := by
      funext i
      fin_cases i <;> norm_num [fractions, population, Fin.sum_univ_three]
    simpa only [hFrac] using h
  · norm_num [sample, Params.shifted, Params.netGrowth]

private noncomputable def mass_curve (t : ℝ) : State 2 := ![2 - 6 * t, 3 + 6 * t]

example : HasDerivAt (fun t => fractions (mass_curve t) 0) (-6 / 5) 0 ∧
    massAction 1 (fractions (mass_curve 0)) 0 = -6 / 25 ∧
    (-6 / 5 : ℝ) ≠ massAction 1 (fractions (mass_curve 0)) 0 := by
  have hLaw := (demographic_redundancy (sample 1) (sample_admissible 1 (by norm_num))
    (sample_growth 1)).2.1
  have hState : PopulationState (mass_curve 0) := by
    constructor
    · intro i
      fin_cases i <;> norm_num [mass_curve]
    · norm_num [population, Fin.sum_univ_two, mass_curve]
  have hD : ∀ i, HasDerivAt (fun t => mass_curve t i) (massAction 1 (mass_curve 0) i) 0 := by
    intro i
    fin_cases i
    · convert ((hasDerivAt_id (0 : ℝ)).const_mul 6).const_sub 2 using 1 <;>
        norm_num [mass_curve, massAction]
    · convert ((hasDerivAt_id (0 : ℝ)).const_mul 6).const_add 3 using 1 <;>
        norm_num [mass_curve, massAction]
  have h := hLaw.2 1 mass_curve 0 (by norm_num) hState
    (by norm_num [population, Fin.sum_univ_two, mass_curve])
    (by norm_num [mass_curve]) hD
  refine ⟨?_, ?_, ?_⟩
  · convert h.2.1 using 1
    norm_num [fractions, population, Fin.sum_univ_two, mass_curve]
  · norm_num [massAction, fractions, population, Fin.sum_univ_two, mass_curve]
  · convert h.2.2 using 1
    norm_num [massAction, fractions, population, Fin.sum_univ_two, mass_curve]

end DomainsTest.Biology.Epidemiology.DemographicRedundancy
