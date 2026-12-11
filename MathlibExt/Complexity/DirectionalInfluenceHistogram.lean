/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset
open scoped symmDiff

/-- **A random truth table has a binomial number of pivotal pairs in a fixed direction.**
Write $m$ for the number of inputs after one coordinate is removed. Encode the two slices
of a truth table by their sets of true entries $A,B$. The coordinate is pivotal on a pair
exactly when its index belongs to $A\mathbin{\triangle}B$. After fixing either slice,
precisely $\binom{m}{k}$ slices have $k$ such pairs. Thus under the uniform law the
conditional and unconditional probabilities are both $\binom{m}{k}/2^m$; for $m>0$ the
fraction of inputs pivotal is $k/m$. No independence between directions is assumed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.12, p. 62, which asks for the mean coordinate and total
influences of a random Boolean function. The full conditional histogram of the pivotal-pair
count, its binomial probabilities and independence from either fixed slice are proved here; this
result does not assert independence across directions. -/
theorem directional_influence_histogram {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) :
    let m := Fintype.card I
    let N := fun A B : Finset I => (A ∆ B).card
    (∀ A, (univ.filter (fun B => N A B = k)).card = m.choose k ∧
      (univ.filter (fun B => N B A = k)).card = m.choose k) ∧
      ((univ.filter (fun p : Finset I × Finset I => N p.1 p.2 = k)).card : ℝ) /
        Fintype.card (Finset I × Finset I) = (m.choose k : ℝ)/2^m := by
  classical
  intro m N
  have count (A : Finset I) : (univ.filter (fun B => N A B = k)).card = m.choose k := by
    let e : Finset I ≃ Finset I := (show Function.Involutive (fun B => A ∆ B) from
      fun B => symmDiff_symmDiff_cancel_left A B).toPerm _
    have h : (univ.filter (fun B => N A B=k)).map e.toEmbedding =
        (univ : Finset I).powersetCard k := by
      ext B; simp only [mem_map,mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ]
      constructor
      · rintro ⟨T,h,rfl⟩; exact h
      · intro h; exact ⟨A ∆ B,by simpa [N] using h,symmDiff_symmDiff_cancel_left A B⟩
    simpa [m] using congrArg Finset.card h
  refine ⟨fun A => ⟨count A,by simpa [N,symmDiff_comm] using count A⟩,?_⟩
  have total : (univ.filter (fun p : Finset I × Finset I => N p.1 p.2 = k)).card =
      (2^m)*(m.choose k) := by
    rw [card_filter,Fintype.sum_prod_type]; simp_rw [← card_filter,count]; simp [m]
  rw [total,Fintype.card_prod,Fintype.card_finset]; dsimp only [m]; push_cast; field_simp

end MathlibExt.Complexity
