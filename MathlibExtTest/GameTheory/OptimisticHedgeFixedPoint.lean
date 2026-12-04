/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.OptimisticHedgeFixedPoint

/-! Import-client tests for `MathlibExt.GameTheory.OptimisticHedgeFixedPoint`. -/

namespace MathlibExtTest.OptimisticHedgeFixedPoint

open MathlibExt.GameTheory.OptimisticHedge
open MathlibExt.GameTheory.OptimisticHedge.Examples

/-- Rock-paper-scissors as a loss matrix for the row player. -/
def rps : Fin 3 → Fin 3 → ℝ := ![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]]

noncomputable def third : Fin 3 → ℝ := fun _ => 1 / 3

theorem rps_equalizing : Equalizing rps (third, third) := by
  refine ⟨fun _ => by norm_num [third], fun _ => by norm_num [third], ?_, ?_, ⟨0, fun i => ?_⟩,
    ⟨0, fun j => ?_⟩⟩
  · simp [third]
  · simp [third]
  · fin_cases i <;> simp [rowLoss, rps, third, Fin.sum_univ_three]
  · fin_cases j <;> simp [colGain, rps, third, Fin.sum_univ_three]

/-- Three actions: uniform rock-paper-scissors is fixed, gap `0`, at time `1000`, `η = 5`. -/
example : omwu rps 5 (third, third) 1000 = (third, third) ∧
    dualityGap rps (omwu rps 5 (third, third) 1000) = 0 :=
  ⟨omwu_of_equalizing rps_equalizing 5 1000, dualityGap_omwu_of_equalizing rps_equalizing 5 1000⟩

/-- The non-uniform pennies start is not fixed and has positive gap. -/
example : (omwu pennies (1 / 10) (half, twoThirds) 1).1 0 ≠ 1 / 2 ∧
    0 < dualityGap pennies (half, twoThirds) :=
  ⟨(pennies_moves_row (by norm_num)).ne, by rw [dualityGap_pennies_half_twoThirds]; norm_num⟩

/-- The second step uses the lag: it is the step from `w₁` with previous profile `w₀`. -/
example (η : ℝ) : omwu pennies η (twoThirds, half) 2 =
    omwuStep pennies η (omwuStep pennies η (twoThirds, half) (twoThirds, half)) (twoThirds, half) :=
  omwu_succ_succ _ _ _ 0

/-- Gap nonnegativity at a non-equilibrium profile. -/
example : 0 ≤ dualityGap pennies (twoThirds, half) :=
  dualityGap_nonneg _ (fun i => by fin_cases i <;> norm_num [twoThirds])
    (fun _ => by norm_num [half]) (by simp [twoThirds]; norm_num) (by simp [half])

end MathlibExtTest.OptimisticHedgeFixedPoint
