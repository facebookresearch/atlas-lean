/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.OpioidUseDisorderReproduction
import Mathlib.Tactic.NormNum

/-! # Zero transmission and a model with all three return paths -/

open WantedExt.Biology.OpioidUseDisorderReproductionWanted
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix
open scoped NNReal

private def cycling : Parameters where
  Λ := 1
  β := 4
  μ := 1
  δ := 0
  η1 := 1
  η2 := 0
  η3 := 1
  ω := 1
  κ := 1
  ρ := 1
  α1 := 1
  α2 := 0
  ε := 0

-- With D = 4, transmission per visit is one. The three return probabilities
-- are 1/6, 1/8 and 1/12, increasing the reproduction number to 8/5.
example : R0 (newInfectionMatrix cycling) (transferMatrix cycling) = 8 / 5 := by
  rw [(relapseCycleFormula cycling (by norm_num [cycling])).2.2.2.2.1]
  norm_num [cycling]

-- At zero transmission the two candidate eigenvalues coincide at zero.
example (p : Parameters) (hm : 0 < p.μ) :
    R0 (newInfectionMatrix {p with β := 0}) (transferMatrix {p with β := 0}) = 0 := by
  rw [(relapseCycleFormula {p with β := 0} hm).2.2.2.2.2]
  simp

example : R0 (newInfectionMatrix {cycling with η2 := 9, α2 := 7, ε := 3})
    (transferMatrix {cycling with η2 := 9, α2 := 7, ε := 3}) = 8 / 5 := by
  have hm : 0 < cycling.μ := by norm_num [cycling]
  exact ((relapseRateComparison cycling hm).1 9 7 3).trans (by
    change R0 (newInfectionMatrix cycling) (transferMatrix cycling) = 8 / 5
    rw [(relapseCycleFormula cycling hm).2.2.2.2.2]
    norm_num [cycling])

example (p : Parameters) (hm : 0 < p.μ) :
    R0 (newInfectionMatrix {p with β := 0}) (transferMatrix {p with β := 0}) <
      R0 (newInfectionMatrix {p with β := 1}) (transferMatrix {p with β := 1}) :=
  (relapseRateComparison p hm).2.2.2.2.2 (show (0 : ℝ≥0) < 1 from zero_lt_one)
