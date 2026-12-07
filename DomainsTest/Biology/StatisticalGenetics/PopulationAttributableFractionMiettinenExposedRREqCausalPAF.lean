/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.PopulationAttributableFractionMiettinenExposedRREqCausalPAF
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Miettinen's formula under confounding

On a confounded two-stratum fixture, the exposed-standardized risk ratio is `8 / 7`, the
exposure prevalence among cases is `8 / 13`, and both Miettinen's formula and the causal
population attributable fraction equal `1 / 13`.
-/

namespace DomainsTest.Biology.StatisticalGenetics.PopulationAttributableFractionMiettinenExposedRREqCausalPAF

open Domains.Biology.StatisticalGenetics.PopulationAttributableFraction
open WantedExt.Biology.StatisticalGenetics.PopulationAttributableFractionWanted

private noncomputable def weights : Fin 2 → ℝ := ![1 / 2, 1 / 2]
private noncomputable def exposure : Fin 2 → ℝ := ![1 / 4, 3 / 4]
private noncomputable def unexposed : Fin 2 → ℝ := ![1 / 4, 1 / 2]
private noncomputable def exposed : Fin 2 → ℝ := ![1 / 2, 1 / 2]

-- Independently calculated values for the confounded fixture below.
private theorem fixture_values :
    exposedStandardizedRR weights exposure unexposed exposed = 8 / 7 ∧
      casePrevalence weights exposure unexposed exposed = 8 / 13 ∧
      causalPAF weights exposure unexposed exposed = 1 / 13 := by
  norm_num [exposedStandardizedRR, casePrevalence, causalPAF, observedRisk, Fin.sum_univ_two,
    weights, exposure, unexposed, exposed]

-- Miettinen's formula with the exposed-standardized risk ratio equals the causal PAF
-- on a confounded two-stratum model.
private theorem applies_on_fixture :
    miettinen (casePrevalence weights exposure unexposed exposed)
        (exposedStandardizedRR weights exposure unexposed exposed) =
      causalPAF weights exposure unexposed exposed := by
  refine miettinen_exposedRR_eq_causalPAF weights exposure unexposed exposed
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro z
    fin_cases z <;> norm_num [weights]
  · norm_num [Fin.sum_univ_two, weights]
  · intro z
    fin_cases z <;> norm_num [exposure]
  · intro z
    fin_cases z <;> norm_num [exposure]
  · intro z
    fin_cases z <;> norm_num [unexposed]
  · intro z
    fin_cases z <;> norm_num [unexposed]
  · intro z
    fin_cases z <;> norm_num [exposed]
  · intro z
    fin_cases z <;> norm_num [exposed]
  · norm_num [Fin.sum_univ_two, weights, exposure, unexposed]
  · norm_num [Fin.sum_univ_two, weights, exposure, exposed]

-- On this fixture the common value is 1 / 13: the risk ratio differs from 1 and the PAF
-- is nonzero, so the equality is not a boundary case.
example :
    miettinen (casePrevalence weights exposure unexposed exposed)
          (exposedStandardizedRR weights exposure unexposed exposed) = 1 / 13 ∧
      causalPAF weights exposure unexposed exposed = 1 / 13 :=
  ⟨applies_on_fixture.trans fixture_values.2.2, fixture_values.2.2⟩

end DomainsTest.Biology.StatisticalGenetics.PopulationAttributableFractionMiettinenExposedRREqCausalPAF
