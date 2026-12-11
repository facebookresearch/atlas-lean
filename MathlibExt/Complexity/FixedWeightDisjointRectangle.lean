/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

private lemma balance_step (k a b : ℕ) (le : a ≤ b) :
    a.choose k * (b+1).choose k ≤ (a+1).choose k * b.choose k := by
  by_cases small : a < k
  · simp [Nat.choose_eq_zero_of_lt small]
  have ka : k ≤ a := by omega
  have kb : k ≤ b := by omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ka
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le le
  have h := Nat.choose_mul_succ_eq (k+u) k
  have j := Nat.choose_mul_succ_eq (k+u+v) k
  rw [show k+u+1-k=u+1 by omega] at h
  rw [show k+u+v+1-k=u+v+1 by omega] at j
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (u+1)*(u+v+1) by positivity)
  calc
    _ = (k+u).choose k * (k+u+v).choose k * ((u+1)*(k+u+v+1)) := by
      rw [show (k+u).choose k * (k+u+v+1).choose k * ((u+1)*(u+v+1)) =
        (k+u).choose k*((k+u+v+1).choose k*(u+v+1))*(u+1) by ring,j.symm]; ring
    _ ≤ (k+u).choose k * (k+u+v).choose k * ((k+u+1)*(u+v+1)) :=
      Nat.mul_le_mul_left _ (by nlinarith only [Nat.zero_le (k*v)])
    _ = _ := by rw [show (k+u+1).choose k*(k+u+v).choose k*((u+1)*(u+v+1)) =
      ((k+u+1).choose k*(u+1))*(k+u+v).choose k*(u+v+1) by ring,h.symm]; ring

private lemma halves (m k t : ℕ) (le : t ≤ 2 * m) :
    t.choose k * (2*m-t).choose k ≤ m.choose k ^ 2 := by
  have half (d : ℕ) (small : d ≤ m) : (m-d).choose k * (m+d).choose k ≤ m.choose k ^ 2 := by
    induction d with
    | zero => simp [sq]
    | succ d ih =>
      have step := balance_step k (m-(d+1)) (m+d) (by omega)
      rw [show m-(d+1)+1=m-d by omega] at step
      exact step.trans (ih (by omega))
  by_cases h : t ≤ m
  · simpa [show m-(m-t)=t by omega,show m+(m-t)=2*m-t by omega] using half (m-t) (by omega)
  · simpa [show m-(t-m)=2*m-t by omega,show m+(t-m)=t by omega,Nat.mul_comm] using
      half (t-m) (by omega)

/-- **Largest all-disjoint rectangle on the equal-weight slice.**
Both inputs are $k$-element subsets of a universe with $2m$ elements. The maximum number
of pairs in a rectangle consisting entirely of disjoint pairs is $\binom mk^2$. A rectangle
is a product of two input families, either possibly empty. The bound is attained by taking
all $k$-subsets of one half for the rows and of its complement for the columns, including
when $k>m$ and the maximum is zero.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 1, Claim 1.15, pp. 22–23, and Claim 1.28, p. 28.
This is the equal-weight specialization and sharp balanced-split optimization. -/
theorem fixed_weight_disjoint_rectangle (m k : ℕ) :
    let valid := fun A B : Finset (Finset (Fin (2*m))) =>
      (∀ x ∈ A, x.card = k) ∧ (∀ y ∈ B, y.card = k) ∧ ∀ x ∈ A, ∀ y ∈ B, Disjoint x y
    (∀ A B, valid A B → A.card*B.card ≤ m.choose k ^ 2) ∧
      ∃ A B, valid A B ∧ A.card*B.card = m.choose k ^ 2 := by
  classical
  intro valid; constructor
  · rintro A B ⟨rows,cols,cross⟩; let U := A.biUnion id
    have a : A ⊆ U.powersetCard k := fun x hx => mem_powersetCard.mpr
      ⟨fun i hi => mem_biUnion.mpr ⟨x,hx,hi⟩,rows x hx⟩
    have b : B ⊆ Uᶜ.powersetCard k := by
      intro y hy; refine mem_powersetCard.mpr ⟨?_,cols y hy⟩; intro i hi; apply mem_compl.mpr
      rintro h; obtain ⟨x,hx,hit⟩ := mem_biUnion.mp h
      exact disjoint_left.mp (cross x hx y hy) hit hi
    have sz := Nat.mul_le_mul (card_le_card a) (card_le_card b)
    simp only [card_powersetCard,card_compl,Fintype.card_fin] at sz
    exact sz.trans (halves m k U.card (by simpa using U.card_le_univ))
  · obtain ⟨U,_,size⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2*m))))
      (show m ≤ univ.card by simp; omega)
    refine ⟨U.powersetCard k,Uᶜ.powersetCard k,⟨fun _ h => (mem_powersetCard.mp h).2,
      fun _ h => (mem_powersetCard.mp h).2,?_⟩,?_⟩
    · intro x hx y hy; exact disjoint_left.mpr fun i a b =>
        mem_compl.mp ((mem_powersetCard.mp hy).1 b) ((mem_powersetCard.mp hx).1 a)
    · simp [size,card_compl,show 2*m-m=m by omega,sq]

end MathlibExt.Computability.CommunicationComplexity
