/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.LinearProgrammingCentralPath
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix MathlibExt.Analysis.LPBarrier

namespace MathlibExtTest.Analysis.LPBarrier

private def A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
private def b : Fin 1 → ℝ := ![3]
private def c : Fin 2 → ℝ := ![3, 2]
private def y : Fin 1 → ℝ := ![1]
private def s : Fin 2 → ℝ := ![2, 1]
private def x : Fin 2 → ℝ := ![1, 2]
private def z : Fin 2 → ℝ := ![2, 1]

private theorem hx : x ∈ positiveFeasible A b := by
  apply mem_positiveFeasible_iff.mpr
  constructor
  · ext i
    fin_cases i
    norm_num [A, b, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro j
    fin_cases j <;> norm_num [x]

private theorem hz : z ∈ positiveFeasible A b := by
  apply mem_positiveFeasible_iff.mpr
  constructor
  · ext i
    fin_cases i
    norm_num [A, b, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro j
    fin_cases j <;> norm_num [z]

private theorem hdual : Aᵀ *ᵥ y + s = c := by
  ext i
  fin_cases i <;> norm_num [A, y, s, c, Matrix.mulVec, dotProduct, Fin.sum_univ_one]

private theorem hcomp (j : Fin 2) : x j * s j = 2 := by
  fin_cases j <;> norm_num [x, s]

example : ![(0 : ℝ), 3] ∉ positiveFeasible A b := by
  intro h
  have hzero := (mem_positiveFeasible_iff.mp h).2 (0 : Fin 2)
  norm_num at hzero

example : ![(1 : ℝ), 1] ∉ positiveFeasible A b := by
  intro h
  have hRow := congrFun (mem_positiveFeasible_iff.mp h).1 (0 : Fin 1)
  norm_num [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hRow

example : objective c 2 z - objective c 2 x = 1 := by
  norm_num [objective_eq, dotProduct, Fin.sum_univ_two, c, x, z, Real.log_one]

example : objective c 2 z - objective c 2 x =
    2 * (1 / 2 - (Real.log 2 + Real.log (1 / 2))) := by
  have gap := objective_sub_eq_sum_of_certificate hx hz hdual hcomp
  norm_num [Fin.sum_univ_two, x, z] at gap ⊢
  exact gap

example : objective c 2 x < objective c 2 z := by
  apply objective_lt_of_certificate (by norm_num) hx hz hdual hcomp
  intro h
  have hh := congrFun h (0 : Fin 2)
  norm_num [x, z] at hh

example : IsMinOn (objective c 2) (positiveFeasible A b) x :=
  (isMinOn_and_eq_of_certificate (by norm_num) hx hdual hcomp).1

example {u : Fin 2 → ℝ} (hu : u ∈ positiveFeasible A b)
    (hmin : IsMinOn (objective c 2) (positiveFeasible A b) u) : u = x :=
  (isMinOn_and_eq_of_certificate (by norm_num) hx hdual hcomp).2 u hu hmin

private theorem rank_A : A.rank = 1 := by
  have h : Function.Surjective A.mulVecLin := by
    intro u
    refine ⟨![u 0, 0], ?_⟩
    change A *ᵥ ![u 0, 0] = u
    ext i
    fin_cases i
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change Module.finrank ℝ (LinearMap.range A.mulVecLin) = 1
  rw [LinearMap.range_eq_top.mpr h, finrank_top]
  simp

/-- The exact existing fixture also exercises existence, including its dual coordinates. -/
example : ∃ u v w, IsCentralPathPoint A b c 2 u v w ∧ u = x ∧ v = y ∧ w = s := by
  have hxpos := (mem_positiveFeasible_iff.mp hx).2
  have hspos : ∀ j, 0 < s j := by
    intro j
    fin_cases j <;> norm_num [s]
  have h : StandingAssumptions A b c :=
    ⟨rank_A, ⟨x, hxpos, (mem_positiveFeasible_iff.mp hx).1⟩, ⟨y, s, hspos, hdual⟩⟩
  obtain ⟨u, v, w, _, _, _, hu, uniq, _⟩ := existsUnique_centralPath A b c h 2 (by norm_num)
  obtain ⟨e₁, e₂, e₃⟩ := uniq x y s
    ⟨hcomp, (mem_positiveFeasible_iff.mp hx).1, hdual, hxpos, hspos⟩
  exact ⟨u, v, w, hu, e₁.symm, e₂.symm, e₃.symm⟩

-- The feasible set is an unbounded positive ray; strict dual feasibility, not boundedness of
-- that set or nonemptiness of the row index, ensures existence.
example : ∃ u v w, IsCentralPathPoint (0 : Matrix (Fin 0) (Fin 1) ℝ)
    (0 : Fin 0 → ℝ) (fun _ ↦ 1) 2 u v w ∧ u 0 = 2 := by
  let A : Matrix (Fin 0) (Fin 1) ℝ := 0
  let b : Fin 0 → ℝ := 0
  let c : Fin 1 → ℝ := fun _ ↦ 1
  have h : StandingAssumptions A b c := by
    refine ⟨Matrix.rank_zero, ⟨fun _ ↦ 1, fun _ ↦ one_pos, ?_⟩, 0, c, fun _ ↦ one_pos, ?_⟩
    · exact Subsingleton.elim _ _
    · simp [A]
  obtain ⟨u, v, w, _, _, _, hp, _, _⟩ := existsUnique_centralPath A b c h 2 (by norm_num)
  have hw : w 0 = 1 := by
    have hd := congrFun hp.2.2.1 0
    simpa [A, c] using hd
  exact ⟨u, v, w, hp, by simpa [hw] using hp.1 0⟩

end MathlibExtTest.Analysis.LPBarrier
