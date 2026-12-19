/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # Comparing grade totals under a bounded convex change of score scale -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ConvexGradeRecoding
open Finset

/-- **Candidate lead with stretched upper grade gaps.** On an ordered scale with $n$
boundaries, $d_i$ is the first candidate's high-grade weight less the second's at cutoff
$i$. If all spacings equal one, the score lead is the sum of the $d_i$. A nonnegative
stretch $u_k$ increases every spacing from boundary $k$ upward. Thus the spacing at $i$
is one plus the cumulative stretches through $i$. A total stretch budget $B$ is exactly
a ceiling $1+B$ on the largest spacing in this nondecreasing family. Ballots do not change.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.2, p. 218, describes social
ranking. The common convex recoding of grade spacings is defined here. -/
def lead (n : ℕ) (d u : ℕ → ℝ) := ∑ i ∈ range n, d i * (1+∑ j ∈ range (i + 1), u j)

/-- **Worst admissible recoding and first loss of a strict grade lead.** Take each suffix
sum of the cutoff leads, including the empty suffix with value zero, and let $m$ be their
minimum. Under nonnegative stretch budget $B$, the least score lead is the unrecoded lead
$D$ plus $Bm$. A single stretch at a minimizing suffix attains it (use no stretch for the
empty suffix). When $D>0$, some scale erases the strict lead exactly when $m<0$ and
$B≥D/(-m)$. A negative cutoff by itself is not sufficient: it is a negative *suffix sum*
that can overturn the ranking. Zero budget and unused budgets are allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.2, p. 218, concerns ranking
from individual reports. The convex grade-scale margin and reversal budget are proved here. -/
theorem margin (n : ℕ) (d : ℕ → ℝ) :
    let tail := fun j : ℕ => ∑ i ∈ range n, if j ≤ i then d i else 0
    let D := ∑ i ∈ range n, d i; let m := (range (n + 1)).inf' ⟨0, by simp⟩ tail
    let ok := fun (B : ℝ) (u : ℕ → ℝ) => (∀ i < n, 0 ≤ u i) ∧ (∑ j ∈ range n, u j) ≤ B
    m ≤ 0 ∧ ∀ B : ℝ, 0 ≤ B → IsLeast {z | ∃ u, ok B u ∧ lead n d u=z} (D + B * m) ∧
      (0 < D → ((∃ u, ok B u ∧ lead n d u ≤ 0) ↔ m < 0 ∧ D / (-m) ≤ B)) := by
  classical
  intro tail D m ok
  have last : tail n=0 := sum_eq_zero (fun i hi => by simp [not_le.mpr (mem_range.mp hi)])
  have small j (hj : j ≤ n) : m ≤ tail j := inf'_le tail (mem_range.mpr (by omega))
  have non := (small n le_rfl).trans_eq last
  have eval u : lead n d u=D+∑ j ∈ range n, u j * tail j := by
    have row i (hi : i ∈ range n) :
        (∑ j ∈ range (i + 1), u j)=∑ j ∈ range n, if j ≤ i then u j else 0 := by
      have sub : range (i + 1) ⊆ range n := range_mono (mem_range.mp hi)
      calc
        _ = ∑ j ∈ range (i + 1), if j ≤ i then u j else 0 := by
          apply sum_congr rfl; intro j hj; rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj))]
        _ = _ := sum_subset sub (fun j _ no => by
          simp [show ¬j ≤ i by intro h; exact no (mem_range.mpr (by omega))])
    dsimp [lead]; simp_rw [mul_add, mul_one]; rw [sum_add_distrib]; congr 1
    calc
      _ = ∑ i ∈ range n,∑ j ∈ range n, d i * (if j ≤ i then u j else 0) := by
        apply sum_congr rfl; intro i hi; rw [row i hi, mul_sum]
      _ = _ := by
        rw [sum_comm]; apply sum_congr rfl; intro j _; dsimp [tail]; rw [mul_sum]
        apply sum_congr rfl; intro i _; split_ifs <;> ring
  refine ⟨non, ?_⟩; intro B nb
  have lower u (valid : ok B u) : D + B * m ≤ lead n d u := by
    rw [eval]; apply add_le_add_right; have total := mul_le_mul_of_nonpos_right valid.2 non
    rw [sum_mul] at total; exact total.trans (sum_le_sum (fun j hj =>
      mul_le_mul_of_nonneg_left (small j (mem_range.mp hj).le) (valid.1 j (mem_range.mp hj))))
  obtain ⟨k, km, eq⟩ := exists_mem_eq_inf' (s := range (n + 1)) ⟨0, by simp⟩ tail
  let u := fun i : ℕ => if i=k then B else 0
  have paid : ok B u := by
    refine ⟨fun i _ => by dsimp [u]; split_ifs <;> linarith, ?_⟩
    dsimp [u]; rw [sum_ite_eq']; split_ifs <;> linarith
  have att : lead n d u=D + B * m := by
    rw [eval]; congr 1; dsimp [u]; simp_rw [ite_mul, zero_mul]; rw [sum_ite_eq']
    change m=tail k at eq; by_cases mem : k ∈ range n
    · rw [ite_eq_left mem, eq]
    · have same : k=n := by have := mem_range.mp km; have := not_lt.mp (mt mem_range.mpr mem); omega
      rw [same, last] at eq; rw [ite_eq_right mem, eq, mul_zero]
  refine ⟨⟨⟨u, paid, att⟩, by rintro _ ⟨x, v, rfl⟩; exact lower x v⟩, ?_⟩; intro pd
  constructor
  · rintro ⟨x, v, erase⟩; have h := (lower x v).trans erase; have neg : m < 0 := by
      by_contra! bad; linarith [mul_nonneg nb bad]
    exact ⟨neg, (div_le_iff₀ (neg_pos.mpr neg)).2 (by linarith only [h])⟩
  · rintro ⟨neg, cap⟩; have h := (div_le_iff₀ (neg_pos.mpr neg)).1 cap
    exact ⟨u, paid, by rw [att]; linarith only [h]⟩

end MathlibExt.GameTheory.ConvexGradeRecoding
