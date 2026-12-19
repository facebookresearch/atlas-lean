/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PivotalMarginalQuadraticEnergy
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example := pivotal_marginal_quadratic_energy

namespace PivotalMarginalQuadraticEnergyTest

private theorem expect_cubeTwo (g : BoolCube 2 → ℝ) :
    (𝔼 x, g x) = (g ![false, false] + g ![false, true] + g ![true, false] +
      g ![true, true]) / 4 := by
  rw [Fintype.expect_eq_sum_div_card, show (univ : Finset (BoolCube 2)) =
    {![false, false], ![false, true], ![true, false], ![true, true]} by decide]
  simp (config := { decide := true }) [Finset.sum_insert, Fintype.card_pi]
  ring

private theorem expect_cubeThree (g : BoolCube 3 → ℝ) :
    (𝔼 x, g x) = (g ![false, false, false] + g ![false, false, true] +
      g ![false, true, false] + g ![false, true, true] + g ![true, false, false] +
      g ![true, false, true] + g ![true, true, false] + g ![true, true, true]) / 8 := by
  rw [Fintype.expect_eq_sum_div_card, show (univ : Finset (BoolCube 3)) =
    {![false, false, false], ![false, false, true], ![false, true, false],
      ![false, true, true], ![true, false, false], ![true, false, true],
      ![true, true, false], ![true, true, true]} by decide]
  simp (config := { decide := true }) [Finset.sum_insert, Fintype.card_pi]
  ring

/-- The dictator on the first of two bits. -/
private noncomputable def dict (x : BoolCube 2) : ℝ := cubeVal (x 0)

example : boolInfluence dict 0 = 1 ∧ boolInfluence dict 1 = 0 := by
  constructor <;>
  norm_num [boolInfluence, expect_cubeTwo, dict, flipCoord, cubeVal, Function.update]

/-- The dictator has zero quadratic energy; the coefficient identity of the theorem gives it. -/
example : ∑ S with S.card = 2, (boolFourierCoeff 2 dict S) ^ 2 = 0 := by
  have hS : (univ.filter fun S : Finset (Fin 2) => S.card = 2) = {{0, 1}} := by decide
  have h := boolFourierCoeff_halfDiff_mul_cubeVal_singleton dict (i := 1) (j := 0) (by decide)
  rw [hS, sum_singleton, Finset.pair_comm, ← h, boolFourierCoeff_eq_expect, expect_cubeTwo]
  norm_num [dict, flipCoord, cubeVal, cubeChi, Function.update]

/-- The monotone sign rule for `x₀ ∨ (x₁ ∧ x₂)`. -/
private noncomputable def orAnd (x : BoolCube 3) : ℝ :=
  if x 0 = true ∨ (x 1 = true ∧ x 2 = true) then 1 else -1

example : boolInfluence orAnd 0 = 3 / 4 := by
  norm_num [boolInfluence, expect_cubeThree, orAnd, flipCoord, Function.update]

/-- The coefficient at `{0, 1}` is `-1/4`, read off the singleton coefficient of the pivotal
function at bit `0` through the theorem's identity. -/
example : boolFourierCoeff 3 orAnd {0, 1} = -1 / 4 := by
  rw [← boolFourierCoeff_halfDiff_mul_cubeVal_singleton orAnd (by decide),
    boolFourierCoeff_eq_expect, expect_cubeThree]
  norm_num [orAnd, flipCoord, cubeVal, cubeChi, Function.update]

end PivotalMarginalQuadraticEnergyTest
