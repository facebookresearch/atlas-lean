/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.SpecificFluxEnzymeCost
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Boundary and optimization tests for specific flux -/

open MetabolicNetwork.SpecificFlux

namespace SpecificFluxTest

private def V : Fin 2 → ℝ := ![1, -1]

private def rates : Bool → Fin 2 → ℝ
  | true => ![2, -2]
  | false => ![1, -1]

-- The reverse reaction has negative flux and negative rate, not negative demand.
-- Both states are admissible, but only the first minimizes cost at unit output.
example : IsGreatest (specificFluxes (ℝ ∙ V) 0 rates 3) 1 := by
  apply (isGreatest_on_fluxLine_iff (V := V) (by norm_num [V]) (by norm_num) one_pos).2
  constructor
  · refine ⟨true, ?_, ?_⟩
    · intro j _
      fin_cases j <;> norm_num [V, rates]
    · norm_num [enzymeCost, Fin.sum_univ_two, V, rates]
  · rintro _ ⟨x, _, rfl⟩
    cases x <;> norm_num [enzymeCost, Fin.sum_univ_two, V, rates]

-- An idle reaction at zero rate may waste enzyme in the unreduced problem.
-- The same expenditure cannot occur in the reduced problem.
example : let k : Unit → Fin 2 → ℝ := fun _ => ![1, 0]
    (4 : ℝ) ∈ unitEnzymeCosts ⊤ 0 k ∧ (4 : ℝ) ∉ reducedCosts ⊤ 0 k := by
  dsimp only
  constructor
  · refine ⟨(), ![1, 3], ?_, Submodule.mem_top, ?_, ?_⟩
    · intro j
      fin_cases j <;> norm_num
    · norm_num [Pi.mul_apply]
    · norm_num [Fin.sum_univ_two]
  · rintro ⟨_, v, _, hr, _, hcost⟩
    norm_num [enzymeCost, Fin.sum_univ_two, hr] at hcost

-- Totalized division alone would assign zero cost here despite the nonzero flux.
example : ¬ Compatible (![1, 0] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ) := by
  intro h
  exact (h 1 (by norm_num)).1 (by norm_num)

end SpecificFluxTest
