/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.AffineLoopNest
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Lex
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! # Regression tests for affine iteration domains, array subscripts, and sequencing -/

open Cslib.Languages.AffineLoopNest

namespace Cslib.Languages.AffineLoopNest.Tests

private abbrev interval : Statement 1 where
  loops := [0]
  loops_nonempty := by decide
  position := 0
  constraints := 2
  bounds :=
    { indexMatrix := !![1; -1]
      parameterMatrix := !![0; 1]
      offset := ![-1, 0] }

-- The affine rows say `1 ≤ i` and `i ≤ p`, with both endpoints included.
example : ![1] ∈ interval.domain ![3] := by
  change ∀ a : Fin 2, 0 ≤ interval.bounds.eval ![3] ![1] a
  rw [Fin.forall_fin_two]
  decide

example : ![3] ∈ interval.domain ![3] := by
  change ∀ a : Fin 2, 0 ≤ interval.bounds.eval ![3] ![3] a
  rw [Fin.forall_fin_two]
  decide

example : ![0] ∉ interval.domain ![3] := by
  change ¬ ∀ a : Fin 2, 0 ≤ interval.bounds.eval ![3] ![0] a
  rw [Fin.forall_fin_two]
  decide

example : ![4] ∉ interval.domain ![3] := by
  change ¬ ∀ a : Fin 2, 0 ≤ interval.bounds.eval ![3] ![4] a
  rw [Fin.forall_fin_two]
  decide

example : ![1] ∉ interval.domain ![0] := by
  change ¬ ∀ a : Fin 2, 0 ≤ interval.bounds.eval ![0] ![1] a
  rw [Fin.forall_fin_two]
  decide

private def rank (array : Bool) : ℕ := if array then 2 else 1

private def access : ArrayReference 1 2 rank where
  array := true
  kind := .write
  subscripts :=
    { indexMatrix := !![2, -1; 1, 0]
      parameterMatrix := !![1; -1]
      offset := ![4, 6] }

example : access.subscripts.eval ![5] ![2, 3] (0 : Fin 2) = 10 := by decide
example : access.subscripts.eval ![5] ![2, 3] (1 : Fin 2) = 3 := by decide

private def statement (outer : ℕ) (inner : List ℕ) (position : ℕ) : Statement 0 where
  loops := outer :: inner
  loops_nonempty := by simp
  position := position
  constraints := 0
  bounds := ⟨0, 0, 0⟩

private def s := statement 2 [0] 1
private def t := statement 2 [1] 0
private def u := statement 4 [] 0

example : commonOuterDepth [1, 2, 7] [1, 3, 7] = 1 := rfl
example : commonOuterDepth [1] [1, 3, 7] = 1 := rfl
example : commonOuterDepth [1] [2] = 0 := rfl

-- In the same shared iteration, source order wins over unrelated inner counters.
example : s.precedes t ![4, 19] ![4, 0] := by
  unfold Statement.precedes
  decide

-- A different common outer index wins over source order.
example : ¬ s.precedes t ![5, 0] ![4, 19] := by
  unfold Statement.precedes
  decide

-- The same statement uses its full vector, and is not before itself at an equal vector.
example : s.precedes s ![4, 2] ![4, 3] := by
  unfold Statement.precedes
  decide

example : ¬ s.precedes s ![4, 2] ![4, 2] := by
  unfold Statement.precedes
  decide

-- Different outer loops have an empty common prefix, so only source order matters.
example : s.precedes u ![88, 19] ![-5] := by
  unfold Statement.precedes
  decide

-- Within a single body, the leaf position (not a loop coordinate) breaks a tie.
private def sibling := statement 2 [0] 2

example : s.precedes sibling ![4, 2] ![4, 2] := by
  unfold Statement.precedes
  decide

example : ¬ sibling.precedes s ![4, 2] ![4, 2] := by
  unfold Statement.precedes
  decide

private abbrev triangular : Statement 1 where
  loops := [0, 1]
  loops_nonempty := by decide
  position := 0
  constraints := 4
  bounds :=
    { indexMatrix := !![1, 0; -1, 0; 0, 1; 1, -1]
      parameterMatrix := !![0; 1; 0; 0]
      offset := ![-1, 0, -1, 0] }

private theorem eval_apply {q d k : ℕ} (f : AffineCoefficients q d k)
    (p : Fin q → ℤ) (i : Fin d → ℤ) (a : Fin k) :
    f.eval p i a = (∑ b, f.indexMatrix a b * i b) +
      (∑ b, f.parameterMatrix a b * p b) + f.offset a := rfl

private theorem finiteBox (d : ℕ) (upper : ℤ) :
    {i : Fin d → ℤ | ∀ k, i k ∈ Set.Icc 1 upper}.Finite := by
  classical
  let := (Set.finite_Icc (1 : ℤ) upper).fintype
  refine (Set.finite_range (fun v : Fin d → Set.Icc (1 : ℤ) upper ↦
    fun k ↦ (v k).val)).subset ?_
  intro i hi
  exact ⟨fun k ↦ ⟨i k, hi k⟩, rfl⟩

-- Iteration and sequencing fragment of Feautrier (1991), Figure 3. The first statement
-- is directly in the outer loop body, and the second is under the next sibling loop.
-- Array subscripts are tested separately above.
private def figure : Program 1 2 Empty where
  statement := ![interval, triangular]
  leafAddresses := by
    intro x y
    fin_cases x <;> fin_cases y <;> decide
  validParameters := {p | 1 ≤ p 0}
  finiteDomain := by
    intro p _ s
    fin_cases s
    · refine (finiteBox 1 (p 0)).subset ?_
      intro i hi
      change ∀ k : Fin 1, 1 ≤ i k ∧ i k ≤ p 0
      rw [Fin.forall_fin_one]
      have hl := hi (0 : Fin 2)
      have hu := hi (1 : Fin 2)
      change 0 ≤ interval.bounds.eval p i (0 : Fin 2) at hl
      change 0 ≤ interval.bounds.eval p i (1 : Fin 2) at hu
      rw [eval_apply] at hl hu
      simp [interval] at hl hu
      exact ⟨by omega, by omega⟩
    · refine (finiteBox 2 (p 0)).subset ?_
      intro i hi
      change ∀ k : Fin 2, 1 ≤ i k ∧ i k ≤ p 0
      rw [Fin.forall_fin_two]
      have h₀ := hi (0 : Fin 4)
      have h₁ := hi (1 : Fin 4)
      have h₂ := hi (2 : Fin 4)
      have h₃ := hi (3 : Fin 4)
      change 0 ≤ triangular.bounds.eval p i (0 : Fin 4) at h₀
      change 0 ≤ triangular.bounds.eval p i (1 : Fin 4) at h₁
      change 0 ≤ triangular.bounds.eval p i (2 : Fin 4) at h₂
      change 0 ≤ triangular.bounds.eval p i (3 : Fin 4) at h₃
      rw [eval_apply] at h₀ h₁ h₂ h₃
      simp [triangular, Fin.sum_univ_two] at h₀ h₁ h₂ h₃
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  rank := Empty.elim
  references := fun _ ↦ 0
  reference := fun _ ↦ Fin.elim0

private def firstAt (i : ℤ) (hi : ![i] ∈ interval.domain ![4]) : figure.Instance ![4] :=
  ⟨0, ⟨![i], hi⟩⟩

private def secondAt (i j : ℤ) (hij : ![i, j] ∈ triangular.domain ![4]) :
    figure.Instance ![4] :=
  ⟨1, ⟨![i, j], hij⟩⟩

private def firstThree := firstAt 3 (by
  change ∀ a : Fin 2, 0 ≤ interval.bounds.eval ![4] ![3] a
  rw [Fin.forall_fin_two]
  decide)

private def firstFour := firstAt 4 (by
  change ∀ a : Fin 2, 0 ≤ interval.bounds.eval ![4] ![4] a
  rw [Fin.forall_fin_two]
  decide)

private def secondThree := secondAt 3 2 (by
  change ∀ a : Fin 4, 0 ≤ triangular.bounds.eval ![4] ![3, 2] a
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  decide)

-- A statement precedes the sibling inner loop at equal outer index.
example : figure.precedes firstThree secondThree := by
  unfold Program.precedes Statement.precedes
  decide

example : ¬ figure.precedes secondThree firstThree := by
  unfold Program.precedes Statement.precedes
  decide

-- At unequal shared outer index, the inner loop instance in iteration 3 comes first.
example : figure.precedes secondThree firstFour := by
  unfold Program.precedes Statement.precedes
  decide

example : ¬ figure.precedes firstFour secondThree := by
  unfold Program.precedes Statement.precedes
  decide

-- A simple statement cannot occupy the position of a loop containing another leaf.
example : (statement 0 [] 1).sourceAddress.IsPrefix (statement 0 [1] 0).sourceAddress := by
  decide

end Cslib.Languages.AffineLoopNest.Tests
