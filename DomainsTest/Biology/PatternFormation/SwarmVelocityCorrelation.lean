/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PatternFormation.SwarmVelocityCorrelation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Worked finite swarms and the bin-endpoint conventions -/

open SwarmVelocityCorrelation Finset

noncomputable section

private def x : Fin 4 → ℝ := ![0, 1, 4, 7]
private def v : Fin 4 → ℝ := ![1, 1, -1, -1]

-- The later positions can realize these as fitted, not just arbitrarily supplied, residuals:
-- take all earlier positions at zero. No rotation or scale of that frame changes the loss.
example : IsCollectiveFit (fun _ : Fin 4 => (0 : ℝ)) v (.refl ℝ ℝ) 1 := by
  constructor <;> intro z <;> simp [fluctuation, centered]

example (i : Fin 4) : fluctuation (fun _ : Fin 4 => (0 : ℝ)) v (.refl ℝ ℝ) 1 i = v i := by
  norm_num [fluctuation, centered, v, Fin.sum_univ_succ]

-- A pure expansion by two plus a translation has no residual at either animal.
example (i : Fin 2) : fluctuation (![1, 3] : Fin 2 → ℝ) ![12, 16] (.refl ℝ ℝ) 2 i = 0 := by
  fin_cases i <;> norm_num [fluctuation, centered, Fin.sum_univ_succ]

private theorem energy : meanSquare v = 1 := by
  norm_num [meanSquare, Real.inner_apply, v, Fin.sum_univ_succ]

private theorem unit_fluctuations (i : Fin 4) : dimensionless v i = v i := by
  simp [dimensionless, energy]

private theorem near_pairs : radialPairs x (Set.Ioo 0 (0 + 3 / 2)) = {(0, 1), (1, 0)} := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> norm_num [radialPairs, x, Real.dist_eq, Set.mem_Ioo]

private theorem middle_pairs : radialPairs x (Set.Ioo 2 (2 + 3 / 2)) =
    {(1, 2), (2, 1), (2, 3), (3, 2)} := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> norm_num [radialPairs, x, Real.dist_eq, Set.mem_Ioo]

private theorem near_bin : connectedCorrelation x v 0 (3 / 2) = some 1 := by
  classical
  simp only [connectedCorrelation, near_pairs, energy, unit_fluctuations]
  norm_num [v, Real.inner_apply]

private theorem middle_bin : connectedCorrelation x v 2 (3 / 2) = some 0 := by
  classical
  simp only [connectedCorrelation, middle_pairs, energy, unit_fluctuations]
  norm_num [v, Real.inner_apply]

private theorem first_zero : IsCorrelationLength x v {0, 2} (3 / 2) 2 := by
  refine ⟨⟨by simp, by norm_num, middle_bin⟩, ?_⟩
  intro r hr
  rcases hr with ⟨hr, _, hzero⟩
  rcases Set.mem_insert_iff.mp hr with h | h
  · subst r
    simp [near_bin] at hzero
  · exact le_of_eq (Set.mem_singleton_iff.mp h).symm

-- Only the two positive, distance-one pairs enter the cutoff at two.
example : susceptibility x v ⟨2, first_zero⟩ = 1 / 2 := by
  have h : radialPairs x (Set.Iic 2) = {(0, 1), (1, 0)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> norm_num [radialPairs, x, Real.dist_eq, Set.mem_Iic]
  simp only [susceptibility, cumulativeCorrelation, h, unit_fluctuations]
  norm_num [v, Real.inner_apply]

-- At the diameter the most distant pair is included as well.
example : cumulativeCorrelation x v 7 = -1 := by
  apply cumulative_eq_neg_one_of_all_dist_le
  · norm_num [v, Fin.sum_univ_succ]
  · rw [energy]; norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [x, Real.dist_eq]

-- At both open endpoints of (0,1), pairs are excluded; none is different from a zero.
example : connectedCorrelation x v 0 1 = none := by
  have h : radialPairs x (Set.Ioo 0 (0 + 1)) = ∅ := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> norm_num [radialPairs, x, Real.dist_eq, Set.mem_Ioo]
  simp only [connectedCorrelation, h]
  simp

-- Even a populated bin has no measured value when all the residuals vanish.
example : connectedCorrelation x (fun _ => (0 : ℝ)) 0 (3 / 2) = none := by
  simp [connectedCorrelation, meanSquare]

end
