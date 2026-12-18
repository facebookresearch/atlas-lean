/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.Complexity.ParityTesting

open Finset
open scoped BigOperators

private def partials {n : ℕ} (v : Fin n → ZMod 2) (i : Fin (n + 1)) : ZMod 2 :=
  ∑ j, if j.val < i.val then v j else 0

private lemma nextPartial {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    partials v i.succ = partials v i.castSucc + v i := by
  have pt (j : Fin n) : (if j.val < i.succ.val then v j else 0) =
      (if j.val < i.castSucc.val then v j else 0) + (if j=i then v j else 0) := by
    change (if j.val < i.val + 1 then v j else 0) =
      (if j.val < i.val then v j else 0) + (if j=i then v j else 0)
    by_cases e : j=i
    · subst j; simp
    · have ne : j.val ≠ i.val := fun h => e (Fin.ext h)
      by_cases h : j.val < i.val
      · simp [e,h,show j.val < i.val+1 by omega]
      · simp [e,h,show ¬j.val < i.val+1 by omega]
  unfold partials; rw [sum_congr rfl (fun j _ => pt j),sum_add_distrib]; simp

/-- **A linear-size three-probe proximity proof for binary inner product.**
The input consists of two binary strings of the same positive length $n$. A valid input
has inner product one modulo two. The proof supplies $n$ product bits and $n+1$ prefix bits.
Choose one of $2n+2$ checks uniformly: check a coordinate product, one prefix update, or
one of the two endpoint values. Every check reads at most three bits. Every valid input
has a proof passing all checks. For every input and proof, there is a valid input differing
in at most twice the number of failed checks, counting the two strings separately. Thus
rejection is at least one quarter of relative distance, normalized by the $2n$ input bits.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Example 7.15, p. 180, gives a partial-sum proof for ordinary parity.
Exercise 7.17(a), p. 197, asks for a three-query linear-length proximity system for inner
product with a positive constant rejection rate. The particular product/prefix proof, check
probabilities and bounds are proved here. -/
theorem inner_product_proximity_chain {n : ℕ} [NeZero n] :
    let dot (x y : Fin n → ZMod 2) := ∑ j, x j*y j
    let score (x y v : Fin n → ZMod 2) (u : Fin (n + 1) → ZMod 2) :=
      (univ.filter fun j => v j ≠ x j*y j).card +
      (univ.filter fun j => u j.succ ≠ u j.castSucc + v j).card +
      (if u 0 ≠ 0 then 1 else 0) + (if u (Fin.last n) ≠ 1 then 1 else 0)
    (∀ x y, dot x y = 1 → ∃ v u, score x y v u = 0) ∧
      ∀ x y v u, ∃ x' y', dot x' y' = 1 ∧
        (univ.filter fun j => x j ≠ x' j).card + (univ.filter fun j => y j ≠ y' j).card ≤
          2*score x y v u := by
  classical
  intro dot score
  have first (v : Fin n → ZMod 2) : partials v 0 = 0 := by simp [partials]
  have last (v : Fin n → ZMod 2) : partials v (Fin.last n) = ∑ j, v j := by
    simp [partials]
  constructor
  · intro x y valid; let v (j : Fin n) := x j*y j
    refine ⟨v,partials v,?_⟩
    have finish : partials v (Fin.last n) = 1 := (last v).trans valid
    simp [score,v,first,nextPartial,finish]
  intro x y v u
  by_cases valid : dot x y = 1
  · exact ⟨x,y,valid,by simp⟩
  have fail : 0 < score x y v u := by
    by_contra! z
    have small : score x y v u = 0 := Nat.eq_zero_of_le_zero z
    simp only [score,Nat.add_eq_zero_iff,card_eq_zero,filter_eq_empty_iff,mem_univ,true_implies,
      not_not] at small
    obtain ⟨⟨⟨prodEq,step⟩,start⟩,endp⟩ := small
    have start' : u 0 = 0 := by split_ifs at start; simp_all
    have end' : u (Fin.last n) = 1 := by split_ifs at endp; simp_all
    have all (i : Fin (n + 1)) : u i = partials v i := by
      induction i using Fin.induction with
      | zero => rw [start',first]
      | succ i ih => rw [step,nextPartial,ih]
    exact valid (by change ∑ j, x j*y j = 1; simpa only [all,last,prodEq] using end')
  let j : Fin n := 0
  let rest := ∑ i ∈ univ.erase j, x i*y i
  let xx := Function.update x j 1
  let yy := Function.update y j (1-rest)
  have off (i : Fin n) (h : i ∈ univ.erase j) : xx i*yy i = x i*y i := by
    simp [xx,yy,(mem_erase.mp h).1]
  have close {a b : Fin n → ZMod 2} (out : ∀ i, i≠j → a i=b i) :
      (univ.filter fun i => a i ≠ b i).card ≤ 1 := by
    apply (card_le_card (t := {j}) ?_).trans_eq (card_singleton _)
    intro i hi; apply mem_singleton.mpr; by_contra no; exact (mem_filter.mp hi).2 (out i no)
  refine ⟨xx,yy,?_,?_⟩
  · dsimp [dot]; rw [← add_sum_erase univ _ (mem_univ j),sum_congr rfl off]
    simp [xx,yy,rest]
  · have a := close (a := x) (b := xx) fun i h => by simp [xx,h]
    have b := close (a := y) (b := yy) fun i h => by simp [yy,h]
    omega

end MathlibExt.Complexity.ParityTesting
