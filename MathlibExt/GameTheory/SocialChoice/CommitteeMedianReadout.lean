/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Recovering the pooled median from committee grade summaries -/

@[expose] public section
namespace MathlibExt.GameTheory.CommitteeMedianReadout
open Finset

/-- **Grade intervals left by a committee summary.** A committee of $2k+3$ reports
minimum $l$, median $m$ and maximum $h$. Reserve slots zero, $k+1$ and $2k+2$ for the
reported values. Each of the $k$ remaining lower-half grades belongs to $[l,m]$ and each
of the $k$ remaining upper-half grades to $[m,h]$. Within a half the order is immaterial.
Thus ballots fitting these intervals have precisely the reported extrema and median,
including ties. No choice outside the $2k+3$ slots counts toward the electorate.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns choosing
an outcome from reports. The three-grade committee reports are defined here. -/
def band (k l m h j : ℕ) : ℕ × ℕ :=
  if j=0 then (l, l) else if j ≤ k then (l, m) else if j=k + 1 then (m, m)
  else if j ≤ 2 * k + 1 then (m, h) else (h, h)

/-- **Exact pooled-median feasibility, with a ballot completion for every allowed grade.**
For finitely many committees, retain each minimum, median and maximum as well as its
size $2k_i+3$. Assume the total electorate has odd size $2H+1$. To test a grade $z$,
count slots whose largest permitted grade is strictly below $z$, and separately those
whose least permitted grade is strictly above $z$. Exactly when both counts are at most
$H$, the entire electorate can have median $z$. Assigning each hidden voter the nearest
permitted grade to $z$ realizes it. Thus there are no missing integer grades between two
feasible pooled medians, even with unequal committee sizes, tied reports or unanimous
committees. This is an identification statement, not a rule that weights every committee
equally in the final vote.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes voting
from preferences. The median identification with three reported grades is derived here. -/
theorem attainable {I : Type*} [Fintype I] (k l m h : I → ℕ) (lm : ∀ i, l i ≤ m i)
    (mh : ∀ i, m i ≤ h i) (H : ℕ) (odd : (∑ i, (2 * k i + 3)) = 2 * H + 1) :
    let P := fun i => range (2 * k i + 3); let R := fun i => band (k i) (l i) (m i) (h i)
    let low := fun i j => (R i j).1; let high := fun i j => (R i j).2
    let count := fun (cond : I → ℕ → Bool) => ∑ i, ((P i).filter (fun j => cond i j)).card
    let ok := fun x : I → ℕ → ℕ => ∀ i,∀ j ∈ P i, x i j ∈ Set.Icc (low i j) (high i j)
    let median := fun x z => count (fun i j => decide (x i j < z)) ≤ H ∧
      count (fun i j => decide (z < x i j)) ≤ H
    let clamp := fun z i j => max (low i j) (min z (high i j))
    let can := fun z => ∃ x, ok x ∧ median x z
    (∀ z, can z ↔ count (fun i j => decide (high i j < z)) ≤ H ∧
        count (fun i j => decide (z < low i j)) ≤ H) ∧
      (∀ z, can z ↔ ok (clamp z) ∧ median (clamp z) z) ∧
      (∀ a b z, a ≤ z → z ≤ b → can a → can b → can z) ∧
      ∀ x, ok x → ∀ a b, median x a → median x b → a=b := by
  classical
  intro P R low high count ok median clamp can
  have order i j : low i j ≤ high i j := by
    dsimp [low, high, R, band]; split_ifs <;> grind [lm i, mh i]
  have inc {f g : I → ℕ → Bool} (imp : ∀ i,∀ j ∈ P i, f i j=true → g i j=true) :
      count f ≤ count g := by
    apply sum_le_sum; intro i _; apply card_le_card; intro j hj
    obtain ⟨a, b⟩ := mem_filter.mp hj; exact mem_filter.mpr ⟨a, imp i j a b⟩
  have fixed z : ok (clamp z) := by intro i j _; dsimp [clamp]; grind [order i j]
  have exactTest z : median (clamp z) z ↔ count (fun i j => decide (high i j < z)) ≤ H ∧
      count (fun i j => decide (z < low i j)) ≤ H := by
    have f i j : (clamp z i j < z) ↔ high i j < z := by dsimp [clamp]; grind [order i j]
    have g i j : (z < clamp z i j) ↔ z < low i j := by dsimp [clamp]; grind [order i j]
    dsimp only [median]; simp_rw [f, g]
  have char z : can z ↔ median (clamp z) z := by
    constructor
    · rintro ⟨x, fit, lo, hi⟩; rw [exactTest]; constructor
      · apply le_trans _ lo; apply inc; intro i j mem val; simp only [decide_eq_true_eq] at val ⊢
        exact (fit i j mem).2.trans_lt val
      · apply le_trans _ hi; apply inc; intro i j mem val; simp only [decide_eq_true_eq] at val ⊢
        exact val.trans_le (fit i j mem).1
    · intro yes; exact ⟨_, fixed z, yes⟩
  have test z := (char z).trans (exactTest z)
  refine ⟨test, fun z => (char z).trans (and_iff_right (fixed z)).symm, ?_, ?_⟩
  · intro a b z az zb aa bb; rw [test] at aa bb ⊢; constructor
    · apply le_trans _ bb.1; apply inc; intro i j _ e; simpa using (of_decide_eq_true e).trans_le zb
    · apply le_trans _ aa.2; apply inc; intro i j _ e; simpa using az.trans_lt (of_decide_eq_true e)
  · intro x _ a b ma mb
    have one A B (sm : A < B) (r : median x A) (s : median x B) : False := by
      have lower i : (P i).card ≤ ((P i).filter (fun j => x i j<B)).card+
          ((P i).filter (fun j => A<x i j)).card := by
        have un : P i=((P i).filter (fun j => x i j<B)) ∪ ((P i).filter (fun j => A<x i j)) := by
          ext j; simp only [mem_union, mem_filter]; constructor
          · intro hj; by_cases smaller : x i j < B
            · exact Or.inl ⟨hj, smaller⟩
            · exact Or.inr ⟨hj, by omega⟩
          · rintro (⟨hj, _⟩|⟨hj, _⟩) <;> exact hj
        calc (P i).card = _ := congrArg card un
             _ ≤ _ := card_union_le ..
      have z := sum_le_sum (fun i (_ : i ∈ univ) => lower i); rw [sum_add_distrib] at z
      dsimp [P] at z; simp only [card_range] at z
      have y := r.2; have u := s.1; dsimp [count, P] at y u
      simp only [decide_eq_true_eq] at y u; omega
    rcases lt_trichotomy a b with z|z|z
    · exact (one _ _ z ma mb).elim
    · exact z
    · exact (one _ _ z mb ma).elim

end MathlibExt.GameTheory.CommitteeMedianReadout
