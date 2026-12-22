/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.StrassenCommutator
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace StrassenCommutatorTest
open Matrix Cslib.Complexity.Algebraic Cslib.Complexity.Algebraic.MatrixMultiplicationExponent

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev T : Fin 3 → Mat := ![!![0, 1; 1, 0], !![1, 0; 0, 0], !![0, 0; 0, 1]]

-- The two diagonal slices commute, yet the normalized commutator has full rank:
-- one must not drop the inverse of the first slice from Strassen's expression.
private lemma witness : T 1 * T 2 = T 2 * T 1 ∧
    (T 1 * (T 0)⁻¹ * T 2 - T 2 * (T 0)⁻¹ * T 1).rank = 2 := by
  have inv : (T 0)⁻¹ = T 0 := by
    apply inv_eq_right_inv; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [T, mul_apply, Fin.sum_univ_two, one_apply]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [T, mul_apply, Fin.sum_univ_two]
  · rw [inv]; apply rank_of_det_ne_zero
    norm_num [T, det_fin_two, mul_apply, Fin.sum_univ_two]

example : T ∉ closure {S : Fin 3 → Mat | HasTrilinearRankAtMost S 2} := by
  intro h
  have u : IsUnit (T 0).det := by rw [isUnit_iff_ne_zero]; norm_num [T, det_fin_two]
  have b := strassen_commutator_rank_le T h u
  rw [witness.2] at b; omega

-- Three rank-one terms suffice, so the lower bound in this example is attained.
example : HasTrilinearRankAtMost T 3 := by
  let x : RankOneTrilinearTerm ℂ (Fin 3) (Fin 2) (Fin 2) := ⟨![-1,1,0], ![1,0], ![1,0]⟩
  let y : RankOneTrilinearTerm ℂ (Fin 3) (Fin 2) (Fin 2) := ⟨![-1,0,1], ![0,1], ![0,1]⟩
  let z : RankOneTrilinearTerm ℂ (Fin 3) (Fin 2) (Fin 2) := ⟨![1,0,0], ![1,1], ![1,1]⟩
  refine ⟨[x,y,z], by decide, ?_⟩
  intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [T, x, y, z, RankOneTrilinearTerm.eval]

end StrassenCommutatorTest
