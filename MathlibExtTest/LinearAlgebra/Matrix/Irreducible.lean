/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.Irreducible
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for irreducibility of matrix support -/

open MetaMathlibExt.Matrix Relation

-- The only off-diagonal coupling is from 1 to 0 and has a negative coefficient.
private def oneWay : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -1, 1]

example : oneWay 1 0 ≠ 0 := by norm_num [oneWay]

example : ¬ IsSupportIrreducible oneWay := by
  intro h
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv.trans (Equiv.swap 0 1)
  apply (isSupportIrreducible_iff_no_zero_lower_block oneWay).mp h
  refine ⟨Fin 1, Fin 1, inferInstance, inferInstance, e, Matrix.ext fun i j ↦ ?_⟩
  fin_cases i
  fin_cases j
  change oneWay 0 1 = 0
  rfl

-- The sign of either off-diagonal entry does not affect this criterion.
example : IsSupportIrreducible (!![1, -1; -2, 2] : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine IsSupportIrreducible.of_reachable (r := (· ≠ ·)) ?_ ?_
  · intro i j
    by_cases h : i = j
    · subst j
      exact .refl
    · exact .single h
  · intro i j h
    refine ⟨h, ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num

-- On a three-point chain, the end points reach one another through the middle point.
private def chain : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, Complex.I, 0; -1, 0, Complex.I; 0, -1, 0]

example : IsSupportIrreducible chain := by
  have step₀₁ : ReflTransGen (fun i j ↦ i ≠ j ∧ chain i j ≠ 0) 0 1 :=
    .single ⟨by decide, by simp [chain]⟩
  have step₁₀ : ReflTransGen (fun i j ↦ i ≠ j ∧ chain i j ≠ 0) 1 0 :=
    .single ⟨by decide, by norm_num [chain]⟩
  have step₁₂ : ReflTransGen (fun i j ↦ i ≠ j ∧ chain i j ≠ 0) 1 2 :=
    .single ⟨by decide, by simp [chain]⟩
  have step₂₁ : ReflTransGen (fun i j ↦ i ≠ j ∧ chain i j ≠ 0) 2 1 :=
    .single ⟨by decide, by norm_num [chain]⟩
  intro i j
  fin_cases i <;> fin_cases j
  · exact .refl
  · exact step₀₁
  · exact step₀₁.trans step₁₂
  · exact step₁₀
  · exact .refl
  · exact step₁₂
  · exact step₂₁.trans step₁₀
  · exact step₂₁
  · exact .refl

example (A : Matrix (Fin 1) (Fin 1) ℂ) : IsSupportIrreducible A := by
  intro i j
  rw [Subsingleton.elim j i]

example : IsSupportIrreducible (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro i j
  rw [Subsingleton.elim j i]

-- The pairwise-reachability predicate is vacuous on an empty index type.
example (A : Matrix (Fin 0) (Fin 0) ℝ) : IsSupportIrreducible A :=
  fun i ↦ i.elim0

-- Nonzero off-diagonal entries, of any sign, give support irreducibility, and so does the
-- transpose.
example : IsSupportIrreducible (!![1, -2; 3, 0] : Matrix (Fin 2) (Fin 2) ℝ).transpose :=
  isSupportIrreducible_transpose_iff.2 (.of_forall_ne_zero fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all)

-- `oneWay` is not support-irreducible, so neither is its transpose.
example : ¬ IsSupportIrreducible oneWay.transpose := by
  intro h
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv.trans (Equiv.swap 0 1)
  apply (isSupportIrreducible_iff_no_zero_lower_block oneWay).mp
    (isSupportIrreducible_transpose_iff.1 h)
  refine ⟨Fin 1, Fin 1, inferInstance, inferInstance, e, Matrix.ext fun i j ↦ ?_⟩
  fin_cases i
  fin_cases j
  change oneWay 0 1 = 0
  rfl

-- The positive matrix `!![1, 2; 3, 4]` is irreducible in Mathlib's sense (every entry is a path
-- of length one), so it is support-irreducible.
example : IsSupportIrreducible (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine Matrix.IsIrreducible.isSupportIrreducible ⟨fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num, fun i j => ?_⟩
  let : Quiver (Fin 2) := Matrix.toQuiver (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℝ)
  have he : ∀ a b : Fin 2, (a ⟶ b) := fun a b => ⟨by fin_cases a <;> fin_cases b <;> norm_num⟩
  exact ⟨(Quiver.Path.nil.cons (he i j)), by simp⟩

-- A matrix on one index is support-irreducible, whatever its entry, here over `ℤ`.
example : IsSupportIrreducible (!![(0 : ℤ)]) := IsSupportIrreducible.of_subsingleton _

-- On no index at all the matrix is support-irreducible as well.
example (A : Matrix (Fin 0) (Fin 0) ℝ) : IsSupportIrreducible A :=
  IsSupportIrreducible.of_subsingleton A
