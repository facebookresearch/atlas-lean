/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SARIIqSqReproductionNumber
import Mathlib.Tactic.NormNum

/-!
# Tests for the SARIIqSq basic reproduction number

Concrete instances exercise the reproduction-number equation and the perfect-tracing
limit on a non-degenerate instance, and the equation at the no-tracing boundary.

Source: K. Sarkar, S. Khajanchi and J. J. Nieto, "Modeling and forecasting the COVID-19
pandemic in India", Chaos, Solitons & Fractals (2020), Section 2, system (1), and
Section 2.1, Equation (3), https://doi.org/10.1016/j.chaos.2020.110049 (PMCID: PMC7321056).
-/

namespace DomainsTest.Biology.SARIIqSqReproductionNumber

open Filter Topology
open MathlibExt.Biology.Epidemiology
open WantedExt.Biology.SARIIqSqReproductionNumberWanted

example :
    NextGenerationMatrix.R0
      (infectionMatrix (1 / 2) (1 / 4) 2) (transferMatrix 1 1 1 1 1) = 3 / 16 ∧
    Tendsto (fun ρ : ℝ => NextGenerationMatrix.R0
      (infectionMatrix (1 / 2) ρ 2) (transferMatrix 1 1 1 1 1))
      (𝓝[Set.Ico (0 : ℝ) 1] 1) (𝓝 0) := by
  have h := R0_eq_and_tendsto_perfect_tracing (1 / 2) (1 / 4) 2 1 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨?_, h.2⟩
  convert h.1 using 1; norm_num

example :
    NextGenerationMatrix.R0
      (infectionMatrix (1 / 2) 0 2) (transferMatrix 1 2 1 1 3) = 1 / 6 := by
  have h := R0_eq_and_tendsto_perfect_tracing (1 / 2) 0 2 1 2 1 1 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  convert h.1 using 1; norm_num

end DomainsTest.Biology.SARIIqSqReproductionNumber
