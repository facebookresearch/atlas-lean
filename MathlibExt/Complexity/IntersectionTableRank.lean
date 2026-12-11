/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Matrix

/-- **Rank of a communication table determined by intersections.**
Let $a_U$ be real coefficients indexed by all subsets of $n$ positions. Define the score
of a set $S$ as the sum of $a_U$ over its subsets. If the table entry for row $X$ and
column $Y$ is the score of $X\cap Y$, the real rank of this table equals the number of
nonzero coefficients. In particular no sign or positivity condition is needed. When the
score is Boolean, the identity determines the rank used in the log-rank lower bound.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 2, Fact 2.1, p. 33, Theorem 2.11, p. 35, and the
disjointness and bounded-cardinality examples, pp. 36–37.
The source uses the rank method for disjointness; the formula covers arbitrary scores. -/
theorem intersection_table_rank (n : ℕ) (a : Finset (Fin n) → ℝ) :
    let score := fun S : Finset (Fin n) => ∑ U ∈ S.powerset, a U
    (Matrix.of (fun X Y => score (X ∩ Y))).rank = (univ.filter fun U => a U ≠ 0).card := by
  classical
  intro score
  let Z := Matrix.of (fun X U : Finset (Fin n) => if U ⊆ X then (1:ℝ) else 0)
  have nz : Z.det ≠ 0 := by
    intro zero; obtain ⟨v,ne,kernel⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr zero
    have eq (X : Finset (Fin n)) : ∑ U ∈ X.powerset,v U = 0 := by
      have h := congrFun kernel X
      simpa [Matrix.mulVec,dotProduct,Z,ite_mul, ← sum_filter,
        show (univ.filter (· ⊆ X))=X.powerset by ext; simp] using h
    have vanish (k : ℕ) : ∀ X : Finset (Fin n), X.card=k → v X=0 := by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro X size; have h := eq X; rw [sum_eq_single X] at h
        · exact h
        · intro U sub ne'; exact ih U.card (size ▸ card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨mem_powerset.mp sub,ne'⟩)) U rfl
        · simp
    exact ne (funext fun X => vanish _ _ rfl)
  have decomp : Matrix.of (fun X Y => score (X∩Y)) = Z * diagonal a * Z.transpose := by
    ext X Y; rw [Matrix.mul_apply]
    simp only [Matrix.of_apply,Matrix.mul_diagonal,Matrix.transpose_apply]
    dsimp only [score,Z,Matrix.of_apply]
    rw [show (X∩Y).powerset = univ.filter (fun U => U ⊆ X ∧ U ⊆ Y) by ext; simp]
    rw [sum_filter]; apply sum_congr rfl; intro U _; split_ifs <;> simp_all
  rw [decomp,rank_mul_eq_left_of_det_ne_zero _ _ (by simpa using nz),
    rank_mul_eq_right_of_det_ne_zero _ _ nz,rank_diagonal,Fintype.card_subtype]

end MathlibExt.Computability.CommunicationComplexity
