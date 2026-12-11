/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Energy lost by a finite stochastic averaging step -/

@[expose] public section
namespace RowEnergy

/-- **Replace each value by the average specified by its row.**
Here the weights form a finite real matrix indexed by a common type. The operation itself
is defined without normalizing hypotheses; the energy identity below assumes both row and
column totals equal one.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.A.1, proof of Lemma 7.28, pp. 137–138 and Chapter 7 exercises, Exercise 10, p. 134,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the averaging step used in the
graph estimate. -/
def mix {I : Type*} [Fintype I] (a : I → I → ℝ) (u : I → ℝ) (i : I) := ∑ j, a i j*u j

/-- **Squared-norm loss equals the sum of the local weighted discrepancies.**
For a nonnegative doubly stochastic table the loss is zero precisely when every input value
with positive weight in a row equals that row's output value. Consequently the operation
never increases squared norm, and a permutation matrix preserves it on every input. No
symmetry, spectral assumption, or connectivity of the support is required.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.A.1, proof of Lemma 7.28, pp. 137–138 and Chapter 7 exercises, Exercise 10, p. 134,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source expands this loss for a walk
matrix. The equality condition is proved here for all finite doubly stochastic matrices. -/
theorem defect {I : Type*} [Fintype I] (a : I → I → ℝ) (u : I → ℝ)
    (pos : ∀ i j, 0 ≤ a i j) (row : ∀ i, ∑ j, a i j = 1) (col : ∀ j, ∑ i, a i j = 1) :
    let v := mix a u
    (∑ j, (u j)^2) - (∑ i, (v i)^2) = ∑ i, ∑ j, a i j*(u j-v i)^2 ∧
    (((∑ i, (v i)^2) = ∑ j, (u j)^2) ↔ ∀ i j, 0<a i j → u j=v i) := by
  intro v
  have localEq (i : I) : (∑ j, a i j*(u j-v i)^2) = (∑ j, a i j*(u j)^2) - (v i)^2 := by
    have cell (j : I) : a i j*(u j-v i)^2 =
        a i j*(u j)^2 - (a i j*u j)*(2*v i) + a i j*(v i)^2 := by ring
    simp only [cell,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,row,one_mul]
    change _ - v i*(2*v i) + (v i)^2 = _; ring
  have energy : (∑ j, (u j)^2)-(∑ i, (v i)^2) = ∑ i, ∑ j, a i j*(u j-v i)^2 := by
    simp only [localEq,Finset.sum_sub_distrib]; congr 1
    rw [Finset.sum_comm]; simp [←Finset.sum_mul,col]
  refine ⟨energy,?_⟩
  have nn (i j : I) : 0 ≤ a i j*(u j-v i)^2 := mul_nonneg (pos i j) (sq_nonneg _)
  constructor
  · intro e i j h; rw [e,sub_self] at energy
    have bound := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => nn i j) (Finset.mem_univ i)
    have one := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => nn i j) (Finset.mem_univ j)
    rw [←energy] at bound; have eq := le_antisymm (one.trans bound) (nn i j)
    rcases mul_eq_zero.mp eq with z|z
    · exact False.elim (h.ne' z)
    · nlinarith
  · intro eq; have zero (i j : I) : a i j*(u j-v i)^2=0 := by
      by_cases h : a i j=0
      · simp [h]
      · simp [eq i j (lt_of_le_of_ne (pos i j) (Ne.symm h))]
    simp only [zero,Finset.sum_const_zero] at energy; linarith

end RowEnergy
