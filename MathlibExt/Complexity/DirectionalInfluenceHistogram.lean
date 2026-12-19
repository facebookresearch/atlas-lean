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

/-- **Symmetric-difference counts for pairs of subsets of a finite set.**
Let $I$ be a finite type with $m$ elements and let $k$ be any natural number. For every subset
$A$ of $I$, exactly $\binom{m}{k}$ subsets $B$ satisfy $|A\mathbin{\triangle}B| = k$, and exactly
$\binom{m}{k}$ subsets $B$ satisfy $|B\mathbin{\triangle}A| = k$. Hence, among all ordered pairs
$(A,B)$ of subsets of $I$, the fraction with $|A\mathbin{\triangle}B| = k$ is
$\binom{m}{k}/2^m$. For $k > m$ these counts and the fraction are $0$; for $m = 0$ the fraction
is $1$ at $k = 0$ and $0$ otherwise.

Interpretation: take for $I$ the $m$ inputs left after one coordinate of a Boolean cube is
removed, and for $A,B$ the sets of true entries of the two slices of a truth table. Then
$|A\mathbin{\triangle}B|$ is the number of input pairs on which that coordinate is pivotal, so
for $m > 0$ a uniformly random truth table, also conditionally on either slice, has pivotal
fraction $k/m$ with probability $\binom{m}{k}/2^m$.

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
