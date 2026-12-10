/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SchistosomiasisCycle

/-!
# Tests for the human–snail schistosomiasis model

Checks of the forces of infection, the threshold factors and the disease-free state on the
parameters with every value equal to `1`.
-/

namespace Domains.Biology.Epidemiology.SchistosomiasisCycle

/-- Every parameter equal to `1`. -/
private def ones : Params :=
  ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩

example : ones.Positive := by
  simp only [Params.Positive, ones]; norm_num

-- With no larvae there is no infection.
example (p : Params) : lambdaP p 0 = 0 ∧ lambdaM p 0 = 0 := by
  simp [lambdaP, lambdaM]

-- The saturating force of infection at `P = 1`.
example : lambdaP ones 1 = 1 / 2 := by
  simp only [lambdaP, ones]; norm_num

-- `R_H = 1/3`, `R_S = 1/2` and `R_B = √(1/6)` for unit parameters.
example : RH ones = 1 / 3 ∧ RS ones = 1 / 2 ∧ RB ones = Real.sqrt (1 / 6) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [RB, RH, RS, ones] <;> norm_num

-- The disease-free state has no infection, no larvae and the recruitment-mortality hosts.
example : diseaseFree ones = ![1, 0, 0, 1, 0, 0] := by
  simp only [diseaseFree, ones]; norm_num

-- The disease-free state is an equilibrium of the unit model.
example : field ones (diseaseFree ones) = 0 := by
  funext i; fin_cases i <;> simp [field, diseaseFree, lambdaP, lambdaM, ones]

-- The disease-free state lies in the feasible region of the unit model.
example : diseaseFree ones ∈ feasibleRegion ones := by
  refine ⟨fun i => by fin_cases i <;> simp [diseaseFree, ones], ?_, ?_, ?_, ?_⟩ <;>
    simp [diseaseFree, ones]

-- A state with a negative coordinate is not in the nonnegative states.
example : (![1, -1, 0, 0, 0, 0] : State) ∉ nonnegative := by
  intro h; have := h 1; norm_num at this

end Domains.Biology.Epidemiology.SchistosomiasisCycle
