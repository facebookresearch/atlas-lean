/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.MixingTime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Finset Matrix MathlibExt.Probability.MarkovMixing

-- A stationary one-state chain has already mixed at time zero.
example : mixingTime (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => 1) (1 / 4) = 0 := by
  apply mixingTime_eq_zero_iff.mpr
  apply isMixedAt_iff_distToStationarity_le.mp
  intro x
  obtain rfl : x = 0 := Subsingleton.elim x 0
  norm_num [tvDist, Matrix.one_apply]

private noncomputable def uniformLaw : StochasticMatrix.Distribution 1 where
  val := fun _ => 1 / 2
  nonneg := fun _ => by norm_num
  sum_one := by norm_num [Fin.sum_univ_two]

private theorem tvRow_one_uniformLaw (x : Fin 2) :
    tvRow (1 : Matrix (Fin 2) (Fin 2) ℝ) uniformLaw.val x = 1 / 2 := by
  fin_cases x <;> norm_num [tvRow, uniformLaw, Matrix.one_apply, Fin.sum_univ_two,
    show (0 : Fin 2) ≠ 1 from by decide, show (1 : Fin 2) ≠ 0 from by decide]

-- The two absorbing states stay at TV distance `1/2` from the uniform stationary law.
example : mixingTime (StochasticMatrix.identity 1).toMatrix uniformLaw.val (1 / 4) = ⊤ := by
  have hP : (StochasticMatrix.identity 1).toMatrix = 1 := by
    ext i j
    rfl
  rw [hP, mixingTime_eq_top_iff]
  intro t
  apply lt_of_not_ge
  intro h
  have hx := distToStationarity_le_iff.mp h 0
  rw [one_pow, tvRow_one_uniformLaw] at hx
  norm_num at hx

-- The threshold is inclusive: at tolerance `1/2` the same initial rows already qualify.
example : mixingTime (1 : Matrix (Fin 2) (Fin 2) ℝ) uniformLaw.val (1 / 2) = 0 := by
  apply mixingTime_eq_zero_iff.mpr
  apply distToStationarity_le_iff.mpr
  intro x
  rw [pow_zero, tvRow_one_uniformLaw]

-- The pairwise maximum is `1`, not the distance `1/2` from an identity row to the uniform law.
example (t : ℕ) : pairwiseDist (1 : Matrix (Fin 2) (Fin 2) ℝ) t = 1 := by
  have hrows (x y : Fin 2) :
      tvRow (1 : Matrix (Fin 2) (Fin 2) ℝ) ((1 : Matrix (Fin 2) (Fin 2) ℝ) y) x =
        if x = y then 0 else 1 := by
    fin_cases x <;> fin_cases y <;>
      norm_num [tvRow, Matrix.one_apply, Fin.sum_univ_two,
        show (0 : Fin 2) ≠ 1 from by decide, show (1 : Fin 2) ≠ 0 from by decide]
  apply le_antisymm
  · apply pairwiseDist_le_iff.mpr
    intro x y
    rw [one_pow, hrows]
    split <;> norm_num
  · have h := (pairwiseDist_le_iff.mp (le_refl (pairwiseDist (1 : Matrix (Fin 2) (Fin 2) ℝ) t))) 0 1
    rw [one_pow, hrows, ite_eq_right (by decide)] at h
    exact h

-- The uniform two-state chain first meets the quarter threshold at time one.
example : mixingTime (StochasticMatrix.uniform 1).toMatrix uniformLaw.val (1 / 4) = 1 := by
  have hstat : (StochasticMatrix.uniform 1).IsStationary uniformLaw := by
    intro y
    norm_num [StochasticMatrix.prob_uniform, uniformLaw, Fin.sum_univ_two]
  have h₁ : mixingTime (StochasticMatrix.uniform 1).toMatrix uniformLaw.val (1 / 4) ≤ 1 := by
    apply (StochasticMatrix.mixingTime_le_iff (t := 1) hstat).mpr
    intro x
    have hrow : (StochasticMatrix.uniform 1).matPow 1 x = uniformLaw.val := by
      funext y
      norm_num [StochasticMatrix.matPow_one, StochasticMatrix.prob_uniform, uniformLaw]
    rw [hrow, tvDist_self]
    norm_num
  have h₀ : mixingTime (StochasticMatrix.uniform 1).toMatrix uniformLaw.val (1 / 4) ≠ 0 := by
    intro h
    have hx := distToStationarity_le_iff.mp (mixingTime_eq_zero_iff.mp h) 0
    rw [pow_zero, tvRow_one_uniformLaw] at hx
    norm_num at hx
  exact le_antisymm h₁ (Order.one_le_iff_ne_zero.mpr h₀)
