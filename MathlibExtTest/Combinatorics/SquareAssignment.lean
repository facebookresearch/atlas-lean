/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SquareAssignment
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A two-agent, two-job assignment economy. Ann (agent `0`) values jobs `0, 1` at `3, 1`;
Ben (agent `1`) values them at `2, 4`. Splitting both jobs evenly is a feasible fractional
assignment of welfare `5`; it is the half–half mixture of the two permutation matrices and is
itself not integral. The library guarantee yields a permutation of welfare at least `5`; the
identity assignment has welfare `7`, which is the optimum over the whole assignment polytope,
and the swap, with welfare (or cost) `3`, is the minimum. Dropping the feasibility hypothesis
fails: the all-ones matrix has value `10 > 7`. -/

@[expose] public section

open MathlibExt.Combinatorics.SquareAssignment Matrix

namespace MathlibExtTest.Combinatorics.SquareAssignment

/-- Valuations: row = agent, column = job. -/
def v : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; 2, 4]

/-- Each agent takes half of each job. -/
noncomputable def X : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

theorem X_mem : X ∈ doublyStochastic ℝ (Fin 2) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [X]
  · fin_cases i <;> norm_num [X, Fin.sum_univ_two]
  · fin_cases j <;> norm_num [X, Fin.sum_univ_two]

theorem value_X : assignmentValue v X = 5 := by
  simp [assignmentValue, v, X, Fin.sum_univ_two]; norm_num

theorem value_id : permValue v 1 = 7 := by
  simp [permValue, v, Fin.sum_univ_two]; norm_num

theorem value_swap : permValue v (Equiv.swap 0 1) = 3 := by
  simp [permValue, v, Fin.sum_univ_two]; norm_num

/-- The half–half matrix is the even mixture of the two permutation matrices. -/
theorem X_eq_mixture :
    X = (1 / 2 : ℝ) • (1 : Equiv.Perm (Fin 2)).permMatrix ℝ +
      (1 / 2 : ℝ) • (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

/-- A feasible fractional point need not be integral. -/
theorem X_not_permMatrix (σ : Equiv.Perm (Fin 2)) : X ≠ σ.permMatrix ℝ := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [X, of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq] at h00
  split_ifs at h00 <;> norm_num at h00

/-- The library guarantee applied to the even split. -/
example : ∃ σ : Equiv.Perm (Fin 2), 5 ≤ permValue v σ := by
  obtain ⟨σ, hσ⟩ := exists_perm_assignmentValue_le v X_mem
  exact ⟨σ, value_X ▸ hσ⟩

/-- Every assignment of this economy has welfare at most `7`. -/
theorem permValue_le_seven (σ : Equiv.Perm (Fin 2)) : permValue v σ ≤ 7 := by
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  simp only [permValue, Fin.sum_univ_two]
  generalize σ 0 = a at hne ⊢
  generalize σ 1 = b at hne ⊢
  revert hne
  fin_cases a <;> fin_cases b <;> norm_num [v]

/-- Every assignment of this economy has cost at least `3`. -/
theorem three_le_permValue (σ : Equiv.Perm (Fin 2)) : 3 ≤ permValue v σ := by
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  simp only [permValue, Fin.sum_univ_two]
  generalize σ 0 = a at hne ⊢
  generalize σ 1 = b at hne ⊢
  revert hne
  fin_cases a <;> fin_cases b <;> norm_num [v]

/-- **Fractional welfare optimum.** The LP maximum over the assignment polytope is `7`, attained
by the identity assignment. -/
theorem isGreatest_welfare :
    IsGreatest (assignmentValue v '' (doublyStochastic ℝ (Fin 2) : Set _)) 7 := by
  refine ⟨⟨(1 : Equiv.Perm (Fin 2)).permMatrix ℝ, permMatrix_mem_doublyStochastic, ?_⟩, ?_⟩
  · rw [assignmentValue_permMatrix, value_id]
  · rintro _ ⟨Y, hY, rfl⟩
    exact assignmentValue_le_of_forall_permValue_le v permValue_le_seven hY

/-- **Fractional cost optimum.** The LP minimum over the assignment polytope is `3`, attained by
the swap. -/
theorem isLeast_cost :
    IsLeast (assignmentValue v '' (doublyStochastic ℝ (Fin 2) : Set _)) 3 := by
  refine ⟨⟨(Equiv.swap (0 : Fin 2) 1).permMatrix ℝ, permMatrix_mem_doublyStochastic, ?_⟩, ?_⟩
  · rw [assignmentValue_permMatrix, value_swap]
  · rintro _ ⟨Y, hY, rfl⟩
    obtain ⟨σ, hσ⟩ := MetaMathlibExt.exists_perm_sum_le_of_mem_doublyStochastic hY v
    exact (three_le_permValue σ).trans hσ

/-- The library's maximizing permutation matrix is feasible and has the optimal welfare `7`. -/
example : ∃ σ : Equiv.Perm (Fin 2), σ.permMatrix ℝ ∈ doublyStochastic ℝ (Fin 2) ∧
    assignmentValue v (σ.permMatrix ℝ) = 7 := by
  obtain ⟨σ, hmem, hmax⟩ := exists_permMatrix_isMaxOn v
  refine ⟨σ, hmem, le_antisymm ?_ ?_⟩
  · rw [assignmentValue_permMatrix]; exact permValue_le_seven σ
  · have h : assignmentValue v ((1 : Equiv.Perm (Fin 2)).permMatrix ℝ) ≤
        assignmentValue v (σ.permMatrix ℝ) := hmax permMatrix_mem_doublyStochastic
    rwa [assignmentValue_permMatrix (σ := 1), value_id] at h

/-- The library's minimizing permutation matrix is feasible and has the optimal cost `3`. -/
example : ∃ σ : Equiv.Perm (Fin 2), σ.permMatrix ℝ ∈ doublyStochastic ℝ (Fin 2) ∧
    assignmentValue v (σ.permMatrix ℝ) = 3 := by
  obtain ⟨σ, hmem, hmin⟩ := exists_permMatrix_isMinOn v
  refine ⟨σ, hmem, le_antisymm ?_ ?_⟩
  · have h : assignmentValue v (σ.permMatrix ℝ) ≤
        assignmentValue v ((Equiv.swap (0 : Fin 2) 1).permMatrix ℝ) :=
      hmin permMatrix_mem_doublyStochastic
    rwa [assignmentValue_permMatrix (σ := Equiv.swap 0 1), value_swap] at h
  · rw [assignmentValue_permMatrix]; exact three_le_permValue σ

/-- Boundary: without the doubly stochastic hypothesis the integral bound fails. The all-ones
matrix (each agent takes every job) has value `10`, more than every permutation. -/
theorem feasibility_needed :
    ¬ ∀ Y : Matrix (Fin 2) (Fin 2) ℝ, ∃ σ : Equiv.Perm (Fin 2),
      assignmentValue v Y ≤ permValue v σ := by
  intro h
  obtain ⟨σ, hσ⟩ := h (Matrix.of fun _ _ => 1)
  have h10 : assignmentValue v (Matrix.of fun _ _ => 1) = 10 := by
    simp [assignmentValue, v, Fin.sum_univ_two]; norm_num
  have := permValue_le_seven σ
  linarith

/-- Negative valuations are allowed: with every value negated, the guarantee still applies. -/
example : ∃ σ : Equiv.Perm (Fin 2), assignmentValue (-v) X ≤ permValue (-v) σ :=
  exists_perm_assignmentValue_le (-v) X_mem

end MathlibExtTest.Combinatorics.SquareAssignment

#print axioms MathlibExt.Combinatorics.SquareAssignment.exists_perm_assignmentValue_le
#print axioms MetaMathlibExt.exists_perm_sum_le_of_mem_doublyStochastic
#print axioms MathlibExt.Combinatorics.SquareAssignment.exists_permMatrix_isMaxOn
#print axioms MathlibExt.Combinatorics.SquareAssignment.exists_permMatrix_isMinOn
#print axioms MathlibExt.Combinatorics.SquareAssignment.assignmentValue_le_of_forall_permValue_le
#print axioms MathlibExtTest.Combinatorics.SquareAssignment.isGreatest_welfare
#print axioms MathlibExtTest.Combinatorics.SquareAssignment.isLeast_cost
#print axioms MathlibExtTest.Combinatorics.SquareAssignment.X_eq_mixture
#print axioms MathlibExtTest.Combinatorics.SquareAssignment.X_not_permMatrix
#print axioms MathlibExtTest.Combinatorics.SquareAssignment.feasibility_needed
