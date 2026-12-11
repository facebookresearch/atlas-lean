/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

private def diff {n : ℕ} (a b : Fin n → Bool) := (univ.filter fun y => a y≠b y).card
private def row {n : ℕ} (x : ℕ) (y : Fin n) := decide (y.val<x)
private lemma span {n} (a b : ℕ) (ab : a ≤ b) (bn : b ≤ n) :
    diff (row (n := n) a) (row b) = b-a := by
  let D := univ.filter fun y : Fin n => row a y ≠ row b y
  have eq : D.image Fin.val = Ico a b := by
    ext t; simp only [mem_image,mem_Ico,D,mem_filter,mem_univ,true_and]; constructor
    · rintro ⟨y,h,rfl⟩; simp only [row] at h; grind
    · rintro ⟨lo,hi⟩; exact ⟨⟨t,by omega⟩,by simp [row,hi,not_lt.mpr lo],rfl⟩
  change D.card = _; rw [← card_image_of_injective D Fin.val_injective,eq,Nat.card_Ico]
private lemma symmetric {n} (a b : Fin n → Bool) : diff a b=diff b a := by simp [diff,ne_comm]
private lemma triangle {n} (a b c : Fin n → Bool) : diff a c ≤ diff a b+diff b c := by
  dsimp [diff]; simp only [card_filter, ← sum_add_distrib]; apply sum_le_sum; intro i _
  cases a i <;> cases b i <;> cases c i <;> decide

/-- **Exact message budget for one-way approximate comparison.**
Alice and Bob hold integers from zero through $n-1$, and Bob wants to know whether his
integer is smaller than Alice's. Alice may send one of $m$ messages. There is a deterministic
encoder and decoder with at most $e$ wrong column answers for each possible row if and only
if $n\le m(2e+1)$. For nonempty input sets and uniform Bob input, the error bound applies
conditionally on every Alice input. The decoder need not itself be a comparison rule.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 1, greater-than discussion and Theorem 1.24, p. 25;
Exercise 3.3, p. 52.
This is a rowwise one-way tradeoff, not the draft's two-party distributional upper bound. -/
theorem one_way_comparison_radius (n m e : ℕ) :
    (∃ (send : Fin n → Fin m) (g : Fin m → Fin n → Bool), ∀ x : Fin n,
      (univ.filter fun y : Fin n => decide (y<x) ≠ g (send x) y).card ≤ e) ↔ n ≤ m*(2*e+1) := by
  classical
  constructor
  · rintro ⟨send,g,all⟩
    let A j := univ.filter fun x => send x=j
    have bound j : (A j).card ≤ 2*e+1 := by
      rcases (A j).eq_empty_or_nonempty with empty|non
      · simp [empty]
      obtain ⟨a,ha,minimal⟩ := exists_min_image _ Fin.val non
      have inc : (A j).image Fin.val ⊆ Icc a.val (a.val+2*e) := by
        intro t ht; obtain ⟨b,hb,rfl⟩ := mem_image.mp ht; have ab := minimal b hb
        have both : send a=send b := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
        have le := triangle (row (n := n) a.val) (g (send a)) (row b.val)
        rw [span _ _ ab b.isLt.le,symmetric (g _) (row _),both] at le
        have la : diff (row a.val) (g (send b)) ≤ e := both ▸ all a
        have lb : diff (row b.val) (g (send b)) ≤ e := all b
        exact mem_Icc.mpr ⟨ab,by omega⟩
      have le := card_le_card inc
      rw [card_image_of_injective _ Fin.val_injective,Nat.card_Icc] at le; omega
    have cnt := sum_card_fiberwise_eq_card_filter (univ : Finset (Fin n)) univ send
    have le := sum_le_sum (s := univ) fun j _ => bound j
    change (∑ j,(univ.filter fun x => send x=j).card) ≤ _ at le; rw [cnt] at le; simpa using le
  · intro budget
    let w := 2*e+1
    have pos : 0<w := by dsimp [w]; omega
    let send (x : Fin n) : Fin m :=
      ⟨x.val/w,(Nat.div_lt_iff_lt_mul pos).mpr (x.isLt.trans_le budget)⟩
    let mid (j : Fin m) := min n (j.val*w+e)
    refine ⟨send,fun j => row (mid j),fun x => ?_⟩
    let c := mid (send x)
    have dx := Nat.mod_add_div x.val w; have rem := Nat.mod_lt x.val pos
    have eq : c = min n (w*(x.val/w)+e) := by simp [c,mid,send,mul_comm]
    have bn : c ≤ n := eq ▸ min_le_left ..
    change diff (row x.val) (row c) ≤ e
    by_cases h : x.val ≤ c
    · rw [span _ _ h bn]; have upper := min_le_right n (w*(x.val/w)+e); omega
    · rw [symmetric,span _ _ (by omega) x.isLt.le]; have lim : x.val%w < 2*e+1 := rem
      rw [eq]; omega

end MathlibExt.Computability.CommunicationComplexity
