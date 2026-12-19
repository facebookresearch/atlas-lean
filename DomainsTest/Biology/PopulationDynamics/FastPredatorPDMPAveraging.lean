/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.FastPredatorPDMPAveraging
import Mathlib.Tactic.NormNum

/-! # Boundary and balance checks for the fast-predator model -/

@[expose] public section

namespace FastPredator

private noncomputable def exampleParameters : Parameters :=
  ⟨30, 25 / 2, 1, 2, 1 / 2, 1 / 2, 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

example : exampleParameters.D < exampleParameters.r * exampleParameters.B := by
  norm_num [exampleParameters]

example (p : Parameters) (f : ℕ → ℝ) : p.averagedGenerator f 0 = p.b * (f 1 - f 0) := by
  simp [Parameters.averagedGenerator, Parameters.death, Parameters.birth]

example : exampleParameters.equilibrium 0 = 1 / 4 := by
  norm_num [Parameters.equilibrium, Parameters.growth, exampleParameters]

example (p : Parameters) (k : ℕ) (h t : ℝ) : p.predator 0 k h t = p.equilibrium k := by
  simp [Parameters.predator]

-- With these admissible parameters the first three unnormalized masses are 1, 15/16, 25/24.
-- Thus even strict decrease at the first edge does not imply a global mode at one prey.
example : exampleParameters.weight 1 < exampleParameters.weight 0 ∧
    exampleParameters.weight 0 < exampleParameters.weight 2 := by
  norm_num [Parameters.weight_formula, Finset.prod_range_succ, Parameters.mortality,
    Parameters.equilibrium, Parameters.growth, exampleParameters]

end FastPredator
