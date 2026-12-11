/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

private lemma tangent (c t k : ℕ) :
    (c.choose (k+1) : ℤ) + (t-c : ℤ)*c.choose k ≤ t.choose (k+1) := by
  obtain h|h := le_total c t
  · induction t, h using Nat.le_induction with
    | base => simp
    | succ t h ih =>
      rw [Nat.choose_succ_succ]; push_cast; have le := Nat.choose_le_choose k h
      have L : (c.choose k:ℤ) ≤ t.choose k := by exact_mod_cast le
      linarith
  · induction h using Nat.decreasingInduction with
    | self => simp
    | of_succ r h ih =>
      rw [Nat.choose_succ_succ] at ih; push_cast at ih
      have L : (r.choose k:ℤ) ≤ c.choose k := by exact_mod_cast Nat.choose_le_choose k h.le
      linarith

open Classical in
/-- **A dense Boolean table contains an all-one rectangle on distinct rows.**
For finite row and column sets, with $N$ columns, write the total number of ones as
$Nd+r$, taking $d=r=0$ if $N=0$ and $0\le r<N$ otherwise. Fix $k+1$ no larger than the number
$M$ of rows. Some set of $k+1$ distinct rows has a common one in each of at least
$(N\binom d{k+1}+r\binom dk)/\binom M{k+1}$ columns. Equivalently, those rows and columns
form an all-one rectangle. The formula retains the remainder of the mean column degree.

Source: A. Rao and A. Yehudayoff, [*Communication
Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf), author draft dated
2016-02-22, Lemma 5.4 and its displayed common-neighbor count, p. 65. The book states the $\sqrt
n$-size consequence and proves it by averaging over a random sample; the exact integer
common-neighbor bound with the remainder term is proved here. -/
theorem dense_table_rectangle {X Y : Type*} [Fintype X] [Fintype Y]
    (ones : Y → Finset X) (k : ℕ) (hk : k + 1 ≤ Fintype.card X) :
    let N := Fintype.card Y
    let K := ∑ y, (ones y).card
    let d := K / N
    ∃ S : Finset X, S.card = k+1 ∧ N*d.choose (k+1) + (K%N)*d.choose k ≤
      (Fintype.card X).choose (k+1) * (univ.filter fun y => S ⊆ ones y).card := by
  classical
  intro N K d
  have jensen : N*d.choose (k+1) + K%N*d.choose k ≤ ∑ y,(ones y).card.choose (k+1) := by
    have H := sum_le_sum (s := (univ : Finset Y)) fun y _ => tangent d (ones y).card k
    simp only [sum_add_distrib, ← sum_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at H
    have eq : (K:ℤ) - (N:ℤ)*d = K%N := by
      have z : K%N+N*d=K := Nat.mod_add_div K N
      have zz : (K%N:ℕ)+(N:ℤ)*d=K := by exact_mod_cast z
      linarith
    change (N:ℤ)*d.choose (k+1) + ((∑ y,((ones y).card:ℤ)) - N*d)*d.choose k ≤ _ at H
    rw [← Nat.cast_sum,show (∑ y,(ones y).card)=K from rfl,eq] at H
    exact_mod_cast H
  let choices := (univ : Finset X).powersetCard (k+1)
  have non : choices.Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
  let count (S : Finset X) := (univ.filter fun y => S ⊆ ones y).card
  obtain ⟨S,mem,maxi⟩ := choices.exists_max_image count non
  have sum : ∑ y,(ones y).card.choose (k+1) = ∑ U ∈ choices,count U := by
    simp only [count,card_filter]; rw [sum_comm]; apply sum_congr rfl; intro y _
    rw [← card_filter,show choices.filter (fun U => U⊆ones y) = (ones y).powersetCard (k+1) by
      ext U; simp [choices,and_comm],card_powersetCard]
  refine ⟨S,(mem_powersetCard.mp mem).2,?_⟩; rw [sum] at jensen
  exact jensen.trans ((sum_le_sum (s := choices) fun T h => maxi T h).trans_eq (by
    simp [choices,count,card_powersetCard]))

end MathlibExt.Computability.CommunicationComplexity
