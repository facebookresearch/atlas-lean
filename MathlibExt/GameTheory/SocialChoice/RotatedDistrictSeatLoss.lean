/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Shifting every district on the same street -/

@[expose] public section
namespace MathlibExt.GameTheory.RotatedDistrictSeatLoss
open Finset

/-- **Majority seats before or after the boundary shift.** For $a, b : \mathbb{N} \to \mathbb{N}$,
`seats k n a b false` is the number of $i < n$ with $a_i + b_i \ge k + 1$, and
`seats k n a b true` is the number of $i < n$ with $b_i + a_{i+1} \ge k + 1$. For $i = n - 1$
the second count reads $a_n$, so it is the seat count after a cyclic shift only when
$a_n = a_0$. Intended reading: district $i$ of $2k+1$ voters splits into a leading block of $s$
residents with $a_i$ yes votes and a staying block with $b_i$ yes votes; after every boundary
moves $s$ addresses, the staying block receives the next leading block, and $k+1$ votes win.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Chapter 13, p. 216, describes binary majority.
The equal districts, fixed ballots and boundary shift are defined here. -/
def seats (k n : ℕ) (a b : ℕ → ℕ) (shift : Bool) :=
  ∑ i ∈ range n, if k<b i + a (if shift then i + 1 else i) then 1 else 0

/-- **A shift of $s$ places can cost exactly $s$ of every $s+1$ seats.** Suppose
$1\le s\le k$. For $n$ districts and $a, b : \mathbb{N} \to \mathbb{N}$, assume $a_n = a_0$, and
$a_i \le s$ and $b_i + s \le 2k + 1$ for every $i < n$. Then $(s+1)$ times the seat count before
the shift is at most $ns$ plus $(s+1)$ times the seat count after it (counts as in `seats`).
Conversely, there are $a, b$ such that for every $m$, with $n = m(s+1)$, these assumptions hold,
and $a, b$ win $ms$ seats before the shift and none after it.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Chapter 13, p. 216, supplies majority choice.
The quantitative changes under shifted boundaries are derived here. -/
theorem change (s k : ℕ) (step : 1 ≤ s) (fits : s ≤ k) :
    let roster := fun n (a b : ℕ → ℕ) => a n=a 0 ∧
      ∀ i<n, a i≤s ∧ b i + s≤2 * k + 1
    (∀ n a b, roster n a b → (s + 1) * seats k n a b false≤n * s + (s + 1) * seats k n a b true) ∧
      ∃ a b : ℕ → ℕ,∀ m : ℕ, let n := m * (s + 1)
        roster n a b ∧ seats k n a b false=m * s ∧ seats k n a b true=0 := by
  intro roster
  refine ⟨?_, ?_⟩
  · intro n a b ⟨wrap, cap⟩
    have one i (hi : i<n) : (s + 1) * (if k<b i + a i then 1 else 0) + a (i + 1) ≤
        s + (s + 1) * (if k<b i + a (i + 1) then 1 else 0) + a i := by
      have bound : a (i + 1)≤s := by
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with l|e
        · exact (cap _ l).1
        · change i + 1=n at e; rw [e, wrap]; exact (cap 0 (by omega)).1
      split_ifs <;> simp only [Nat.mul_one, Nat.mul_zero] <;> omega
    have sum := sum_le_sum (s := range n) fun i hi => one i (mem_range.mp hi)
    simp only [sum_add_distrib,← mul_sum, sum_const, card_range, smul_eq_mul] at sum
    have shift := sum_range_succ' a n; rw [sum_range_succ, wrap] at shift
    change (s + 1) * (∑ i ∈ range n, if k<b i + a i then 1 else 0)≤
      n * s + (s + 1) * (∑ i ∈ range n, if k<b i + a (i + 1) then 1 else 0)
    omega
  · let a := fun i => s - i % (s + 1)
    let b := fun i => if i % (s + 1)<s then k + 1 - a i else 0
    have rem i : i % (s + 1)≤s := Nat.le_of_lt_succ (Nat.mod_lt i (by omega))
    have cap i : a i≤s ∧ b i + s≤2 * k + 1 := by dsimp [a, b]; split_ifs <;> omega
    have old i : (if k<b i + a i then 1 else 0 : ℕ)=(if i % (s + 1)=s then 0 else 1) := by
      dsimp [a, b]; have v := rem i; split_ifs <;> omega
    have new i : (if k<b i + a (i + 1) then 1 else 0 : ℕ)=0 := by
      apply ite_eq_right; have v := rem i; dsimp [a, b]
      rw [← Nat.mod_add_mod i (s + 1) 1]; split_ifs with lt
      · rw [Nat.mod_eq_of_lt (by omega : i % (s + 1) + 1<s + 1)]; omega
      · have eq : i % (s + 1)=s := by omega
        rw [eq, Nat.mod_self]; omega
    have chunk m : (∑ i ∈ range (m * (s + 1)), (if i % (s + 1)=s then 0 else 1 : ℕ))=m * s := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, sum_range_add, ih, Nat.succ_mul]; congr 1
        simp only [Nat.mul_add_mod_self_right]; rw [sum_range_succ]
        simp only [Nat.mod_eq_of_lt (by omega : s<s + 1),↓reduceIte, add_zero]
        calc
          _=∑ _i ∈ range s, (1 : ℕ) := by
            apply sum_congr rfl; intro i hi; have h := mem_range.mp hi
            rw [Nat.mod_eq_of_lt (by omega : i<s + 1), ite_eq_right (by omega)]
          _=s := by simp
    refine ⟨a, b, ?_⟩; intro m n
    refine ⟨⟨by dsimp [a, n]; simp, fun i _ => cap i⟩, ?_, ?_⟩
    · change (∑ i ∈ range n, if k<b i + a i then 1 else 0)=m * s
      simp_rw [old]; exact chunk m
    · change (∑ i ∈ range n, if k<b i + a (i + 1) then 1 else 0)=0
      simp_rw [new]; simp

end MathlibExt.GameTheory.RotatedDistrictSeatLoss
