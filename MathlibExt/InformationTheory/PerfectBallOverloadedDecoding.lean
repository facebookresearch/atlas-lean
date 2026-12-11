/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

/-- **An exact covering criterion for optimal overloaded single-error codes.**
Let $C$ be a nonempty codebook in a finite alphabet. Each input stays intact with mass $a$
and moves to any of its neighbors with mass $b$, where $0<b\le a$. For equiprobable
messages, multiply success by $|C|$. The best resulting score is $a|C|+b|N|$, where $N$
consists of the noncodewords adjacent to a codeword. Hence the codebook attains the upper
bound $a|C|+b(|X|-|C|)$ exactly when every noncodeword is covered. In particular *any*
enlargement of a perfect radius-one code attains this fixed-size bound, even when decoding
balls overlap. No regularity is needed for the score identity; probabilistic use requires
normalized rows (in the seven-cube $a=1-p$, $b=p/7$).

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.13, p. 464, asks about the one-flip seven-bit channel and a
zero-error code at $p=7/8$. The finite-codebook optimum and covering equality condition are
derived here in the regime where staying is at least as likely as any single change.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem perfect_ball_overloaded_decoding {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset X) (hc : C.Nonempty) (edge : X → X → Bool) (a b : ℝ) (hb : 0 < b)
    (hab : b ≤ a) :
    let N := Cᶜ.filter fun y => ∃ x ∈ C, edge x y = true
    let score := fun g : X → X => ∑ y, if g y = y then a else if edge (g y) y then b else 0
    let best := a * C.card + b * N.card
    IsGreatest {s | ∃ g : X → X, (∀ y, g y ∈ C) ∧ score g = s} best ∧
      best ≤ a * C.card + b * Cᶜ.card ∧
      (best = a * C.card + b * Cᶜ.card ↔ ∀ y ∉ C, ∃ x ∈ C, edge x y = true) := by
  classical
  intro N score best
  have hn {y} : y ∈ N ↔ y ∉ C ∧ ∃ x ∈ C, edge x y = true := by simp [N]
  let value := fun y => (if y ∈ C then a else 0) + (if y ∈ N then b else 0)
  have val : ∑ y, value y = best := by simp [value,best,sum_add_distrib,mul_comm]
  let g := fun y => if y ∈ C then y else
    if h : ∃ x ∈ C, edge x y = true then h.choose else hc.choose
  have mem y : g y ∈ C := by
    dsimp only [g]; split <;> rename_i h
    · exact h
    · split <;> rename_i e
      · exact e.choose_spec.1
      · exact hc.choose_spec
  have atom y : (if g y = y then a else if edge (g y) y then b else 0) = value y := by
    by_cases c : y ∈ C
    · have no : y ∉ N := fun e => (hn.mp e).1 c
      simp [g,c,value,no]
    · have ne : g y ≠ y := fun e => c (e ▸ mem y)
      rw [ite_eq_right ne]; by_cases h : ∃ x ∈ C, edge x y = true
      · have yes : y ∈ N := hn.mpr ⟨c,h⟩; simp [g,c,h,h.choose_spec.2,value,yes]
      · have no : y ∉ N := fun e => h (hn.mp e).2
        have bad : edge (g y) y ≠ true := fun ee => h ⟨_,mem y,ee⟩
        simp [bad,c,no,value]
  refine ⟨⟨⟨g,mem,?_⟩,?_⟩,?_,?_⟩
  · dsimp only [score]; simp_rw [atom]; exact val
  · rintro _ ⟨f,mf,rfl⟩; rw [←val]; apply sum_le_sum; intro y _
    by_cases c : y ∈ C
    · have no : y ∉ N := fun e => (hn.mp e).1 c
      simp only [value,ite_eq_left c,ite_eq_right no,add_zero]; split
      · exact le_rfl
      · split <;> first | exact hab | exact hb.le.trans hab
    · have ne : f y ≠ y := fun ee => c (ee ▸ mf y)
      simp only [ite_eq_right ne,value,ite_eq_right c,zero_add]; split <;> rename_i h
      · rw [ite_eq_left (hn.mpr ⟨c,_,mf y,h⟩)]
      · split <;> first | exact hb.le | exact le_rfl
  · have hs : N ⊆ Cᶜ := filter_subset _ _
    dsimp only [best]; gcongr
  · dsimp only [best]; rw [add_right_inj,mul_right_inj' hb.ne',Nat.cast_inj]
    constructor
    · intro e y cy; have same : N = Cᶜ := eq_of_subset_of_card_le (filter_subset _ _) e.ge
      exact (hn.mp (by rw [same]; exact mem_compl.mpr cy : y ∈ N)).2
    · intro h; apply congrArg card; exact Subset.antisymm (filter_subset _ _) fun y hy =>
        hn.mpr ⟨mem_compl.mp hy,h y (mem_compl.mp hy)⟩

end InformationTheory
