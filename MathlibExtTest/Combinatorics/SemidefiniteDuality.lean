/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SemidefiniteDuality
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.NormNum

/-!
# Tests for semidefinite programming duality

The two-dimensional trace-one problem with objective `diag(1, 0)` has value one,
strictly feasible points on both sides, and a positive-gap feasible pair.
The examples exercise
`MathlibExt.Combinatorics.SemidefiniteDualityWanted.semidefinite_weak_and_strong_duality`.
-/

namespace MathlibExtTest.Combinatorics.SemidefiniteDuality

open Matrix Set

private def cost : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
private def constraints : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1
private def rhs : Fin 1 → ℝ := fun _ => 1
private def slack (y : Fin 1 → ℝ) := (∑ i, y i • constraints i) - cost
private def primal : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  {X | X.PosSemidef ∧ ∀ i, (constraints i * X).trace = rhs i}
private def dual : Set (Fin 1 → ℝ) := {y | (slack y).PosSemidef}
private def pObj (X : Matrix (Fin 2) (Fin 2) ℝ) := (cost * X).trace
private def dObj (y : Fin 1 → ℝ) := ∑ i, rhs i * y i
private theorem symmetric_cost : cost.IsSymm := Matrix.isSymm_diagonal _
private theorem symmetric_constraints : ∀ i, (constraints i).IsSymm :=
  fun _ => Matrix.isSymm_one
private theorem slack_constant (t : ℝ) :
    slack (fun _ => t) = diagonal ![t - 1, t] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slack, constraints, cost, Matrix.diagonal]
private theorem feasible_half : diagonal ![(1 / 2 : ℝ), 1 / 2] ∈ primal := by
  constructor
  · norm_num [Matrix.posSemidef_diagonal_iff, Fin.forall_fin_succ]
  · intro i
    norm_num [constraints, rhs, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
private theorem strict_half : (diagonal ![(1 / 2 : ℝ), 1 / 2]).PosDef := by
  norm_num [Matrix.posDef_diagonal_iff, Fin.forall_fin_succ]
private theorem feasible_cost : cost ∈ primal := by
  constructor
  · norm_num [cost, Matrix.posSemidef_diagonal_iff, Fin.forall_fin_succ]
  · intro i
    norm_num [constraints, rhs, cost, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
private theorem feasible_one : (fun _ => (1 : ℝ)) ∈ dual := by
  change (slack (fun _ => 1)).PosSemidef
  rw [slack_constant]
  norm_num [Matrix.posSemidef_diagonal_iff, Fin.forall_fin_succ]
private theorem strict_two : (slack (fun _ => (2 : ℝ))).PosDef := by
  rw [slack_constant]
  norm_num [Matrix.posDef_diagonal_iff, Fin.forall_fin_succ]
private theorem cost_value : pObj cost = 1 := by
  norm_num [pObj, cost, Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag,
    Fin.sum_univ_two]
private theorem half_value : pObj (diagonal ![(1 / 2 : ℝ), 1 / 2]) = 1 / 2 := by
  norm_num [pObj, cost, Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag,
    Fin.sum_univ_two]
private theorem constant_value (t : ℝ) : dObj (fun _ => t) = t := by
  simp [dObj, rhs]
private theorem primal_lub : IsLUB (pObj '' primal) 1 := by
  have h := MathlibExt.Combinatorics.SemidefiniteDualityWanted.semidefinite_weak_and_strong_duality
    2 1 (by decide) cost constraints rhs symmetric_cost symmetric_constraints
  apply IsGreatest.isLUB
  refine ⟨⟨cost, feasible_cost, cost_value⟩, ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  have hh := h.1 X hX (fun _ => 1) feasible_one
  change dObj (fun _ => 1) - pObj X = _ ∧ 0 ≤ _ at hh
  rw [constant_value] at hh
  linarith [hh.1, hh.2]
private theorem dual_glb : IsGLB (dObj '' dual) 1 := by
  have h := MathlibExt.Combinatorics.SemidefiniteDualityWanted.semidefinite_weak_and_strong_duality
    2 1 (by decide) cost constraints rhs symmetric_cost symmetric_constraints
  apply IsLeast.isGLB
  refine ⟨⟨(fun _ => 1), feasible_one, constant_value 1⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hh := h.1 cost feasible_cost y hy
  change dObj y - pObj cost = _ ∧ 0 ≤ _ at hh
  rw [cost_value] at hh
  linarith [hh.1, hh.2]

example : dObj (fun _ => 1) - pObj (diagonal ![(1 / 2 : ℝ), 1 / 2]) = 1 / 2 ∧
    0 < ((slack (fun _ => 1)) * diagonal ![(1 / 2 : ℝ), 1 / 2]).trace := by
  have h := MathlibExt.Combinatorics.SemidefiniteDualityWanted.semidefinite_weak_and_strong_duality
    2 1 (by decide) cost constraints rhs symmetric_cost symmetric_constraints
  have hh := h.1 _ feasible_half _ feasible_one
  change dObj (fun _ => 1) - pObj (diagonal ![(1 / 2 : ℝ), 1 / 2]) =
    ((slack (fun _ => 1)) * diagonal ![(1 / 2 : ℝ), 1 / 2]).trace ∧ 0 ≤ _ at hh
  rw [constant_value, half_value] at hh ⊢
  constructor <;> linarith [hh.1]

example : sSup (((↑) : ℝ → EReal) '' (pObj '' primal)) ≤
    sInf (((↑) : ℝ → EReal) '' (dObj '' dual)) := by
  exact (MathlibExt.Combinatorics.SemidefiniteDualityWanted.semidefinite_weak_and_strong_duality
    2 1 (by decide) cost constraints rhs symmetric_cost symmetric_constraints).2.1

example : IsLeast (dObj '' dual) 1 := by
  apply (MathlibExt.Combinatorics.SemidefiniteDualityWanted.semidefinite_weak_and_strong_duality
    2 1 (by decide) cost constraints rhs symmetric_cost symmetric_constraints).2.2.1 1 primal_lub
  exact ⟨_, strict_half, feasible_half.2⟩

example : IsGreatest (pObj '' primal) 1 := by
  apply (MathlibExt.Combinatorics.SemidefiniteDualityWanted.semidefinite_weak_and_strong_duality
    2 1 (by decide) cost constraints rhs symmetric_cost symmetric_constraints).2.2.2.1 1 dual_glb
  exact ⟨_, strict_two⟩

example : cost * slack (fun _ => 1) = 0 := by
  have h := MathlibExt.Combinatorics.SemidefiniteDualityWanted.semidefinite_weak_and_strong_duality
    2 1 (by decide) cost constraints rhs symmetric_cost symmetric_constraints
  apply (h.2.2.2.2 cost feasible_cost _ feasible_one).2.mp
  apply (h.2.2.2.2 cost feasible_cost _ feasible_one).1.mp
  change pObj cost = dObj (fun _ => 1)
  rw [cost_value, constant_value]

example : diagonal ![(1 / 2 : ℝ), 1 / 2] * slack (fun _ => 1) ≠ 0 := by
  have h := MathlibExt.Combinatorics.SemidefiniteDualityWanted.semidefinite_weak_and_strong_duality
    2 1 (by decide) cost constraints rhs symmetric_cost symmetric_constraints
  intro hz
  have he := (h.2.2.2.2 _ feasible_half _ feasible_one).1.mpr
    ((h.2.2.2.2 _ feasible_half _ feasible_one).2.mpr hz)
  change pObj (diagonal ![(1 / 2 : ℝ), 1 / 2]) = dObj (fun _ => 1) at he
  rw [half_value, constant_value] at he
  norm_num at he

example :
    let P : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
      {X | X.PosSemidef ∧ ∀ i : Fin 1, (constraints i * X).trace = -1}
    let D : Set (Fin 1 → ℝ) := {y | (slack y).PosSemidef}
    sSup (((↑) : ℝ → EReal) '' (pObj '' P)) = ⊥ ∧
      sSup (((↑) : ℝ → EReal) '' (pObj '' P)) ≤
        sInf (((↑) : ℝ → EReal) '' ((fun y => ∑ i, (-1 : ℝ) * y i) '' D)) := by
  dsimp only
  have hempty : {X : Matrix (Fin 2) (Fin 2) ℝ |
      X.PosSemidef ∧ ∀ i : Fin 1, (constraints i * X).trace = -1} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro X hx
    have hh := hx.2 0
    simp only [constraints, Matrix.one_mul] at hh
    have hp := hx.1.trace_nonneg
    linarith
  constructor
  · simp only [hempty, Set.image_empty, sSup_empty]
  · exact (MathlibExt.Combinatorics.SemidefiniteDualityWanted.semidefinite_weak_and_strong_duality
      2 1 (by decide) cost constraints (fun _ => -1)
      symmetric_cost symmetric_constraints).2.1

example :
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 0
    let P : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
      {X | X.PosSemidef ∧ ∀ i, (A i * X).trace = 0}
    let D : Set (Fin 1 → ℝ) := {y | ((∑ i, y i • A i) - cost).PosSemidef}
    ¬BddAbove (pObj '' P) ∧ sSup (((↑) : ℝ → EReal) '' (pObj '' P)) ≤
      sInf (((↑) : ℝ → EReal) '' ((fun y => ∑ i : Fin 1, (0 : ℝ) * y i) '' D)) := by
  dsimp only
  constructor
  · rintro ⟨M, hM⟩
    let t : ℝ := max M 0 + 1
    have ht : 0 ≤ t := by dsimp [t]; linarith [le_max_right M 0]
    have hx : t • cost ∈ {X : Matrix (Fin 2) (Fin 2) ℝ |
        X.PosSemidef ∧ ∀ i : Fin 1, ((0 : Matrix _ _ ℝ) * X).trace = 0} :=
      ⟨feasible_cost.1.smul ht, by simp⟩
    have he : pObj (t • cost) = t := by
      change (cost * (t • cost)).trace = t
      rw [Matrix.mul_smul, Matrix.trace_smul]
      change t * pObj cost = t
      rw [cost_value, mul_one]
    have hh := hM ⟨t • cost, hx, he⟩
    dsimp [t] at hh
    linarith [le_max_left M 0]
  · exact (MathlibExt.Combinatorics.SemidefiniteDualityWanted.semidefinite_weak_and_strong_duality
      2 1 (by decide) cost (fun _ => 0) (fun _ => 0)
      symmetric_cost (fun _ => Matrix.isSymm_zero)).2.1

end MathlibExtTest.Combinatorics.SemidefiniteDuality
