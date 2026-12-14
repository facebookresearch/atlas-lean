/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.FourierDephasedDefect
import Mathlib.Tactic

noncomputable section
namespace FourierDephasedDefectTest
open Matrix Matrix.FourierDefect Complex Finset
open scoped Matrix ComplexConjugate BigOperators

example : Module.finrank ℝ (dephasedSpace 1) = 0 := by
  rw [finrank_dephasedSpace]; decide

example : Module.finrank ℝ (dephasedSpace 2) = 0 := by
  rw [finrank_dephasedSpace]; decide

example : Module.finrank ℝ (dephasedSpace 3) = 0 := by
  rw [finrank_dephasedSpace]; decide

example : Module.finrank ℝ (dephasedSpace 4) = 1 := by
  rw [finrank_dephasedSpace]; decide

example : Module.finrank ℝ (dephasedSpace 6) = 4 := by
  rw [finrank_dephasedSpace]; decide

-- In order four the odd-by-odd checkerboard gives an actual nonzero solution
-- to the first-order equations, independent of the dimension formula.
private def pattern : Matrix (Fin 4) (Fin 4) ℝ :=
  of fun j l ↦ if j.val % 2 = 1 ∧ l.val % 2 = 1 then 1 else 0

private lemma fourth_entry (j l : Fin 4) : dftMatrix 4 1 j l = I ^ (j.val * l.val) / 2 := by
  rw [dftMatrix_apply]; norm_num
  have eq : 2 * (Real.pi : ℂ) * I * j.val * l.val / 4 = ((j.val * l.val : ℕ) : ℂ) * ((Real.pi :
    ℂ) / 2 * I) := by push_cast; ring
  rw [eq, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
example : pattern ≠ 0 ∧ pattern ∈ dephasedSpace 4 := by
  constructor
  · intro z; have e := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 1 1) z
    norm_num [pattern] at e
  · refine ⟨by simp [pattern], by simp [pattern], ?_⟩
    intro j k; simp only [fourth_entry]; fin_cases j <;> fin_cases k <;>
      norm_num [Fin.sum_univ_succ, pattern, pow_succ, Complex.I_mul_I, map_ofNat] <;> ring

-- Dephasing alone is not enough: moving only entry (1,1) violates rows 1 and 0.
example : (of fun i j : Fin 4 ↦ if i = 1 ∧ j = 1 then (1 : ℝ) else 0) ∉ dephasedSpace 4 := by
  rintro ⟨_, _, rows⟩; have bad := rows 1 0
  simp only [fourth_entry] at bad
  norm_num [Fin.sum_univ_succ, pow_succ, map_ofNat] at bad

end FourierDephasedDefectTest
end
