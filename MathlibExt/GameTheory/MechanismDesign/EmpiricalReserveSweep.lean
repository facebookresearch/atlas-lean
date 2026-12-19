/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Optimal common reserves on a finite collection of bid profiles -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.EmpiricalReserveSweep

open Finset

/-- **Receipts with one common reserve.** Each observed auction $i$ has nonnegative weight
$w_i$, highest bid $h_i$, and second bid $s_i$ with $0≤s_i≤h_i$. At reserve $r$ a sale
occurs when $r≤h_i$, including equality. A sale pays the greater of the reserve and the
second bid, while no sale pays zero. Weights need not sum to one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.5.1, p. 242, gives the individual
reserve auction rule. The finite weighted collection is defined here. -/
def revenue {I : Type*} [Fintype I] (w h s : I → ℝ) (r : ℝ) :=
  ∑ i, w i * (if r ≤ h i then max r (s i) else 0)

/-- **An optimum occurs at an observed highest bid.** In a nonempty finite collection of
auctions with nonnegative weights and ordered nonnegative bids, there exists a common
nonnegative reserve maximizing total receipts. It can be chosen equal to an observed
highest bid. More precisely, when any auction clears a proposed reserve, moving it up to
the smallest highest bid that clears it weakly increases receipts without changing which
auctions clear. If none clears, the original receipts are zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.5.1, p. 242, specifies allocation
and payment at a reserve. The candidate and maximization statements are proved here. -/
theorem best {I : Type*} [Fintype I] [Nonempty I] (w h s : I → ℝ) (nn : ∀ i, 0 ≤ w i)
    (bids : ∀ i, s i ∈ Set.Icc 0 (h i)) :
    let R := revenue w h s
    (∀ r : ℝ, (∃ j, r ≤ h j) → ∃ j, r ≤ h j ∧ (∀ i, r ≤ h i ↔ h j ≤ h i) ∧ R r ≤ R (h j)) ∧
      ∃ j, IsGreatest (R '' Set.Ici (0 : ℝ)) (R (h j)) := by
  classical
  intro R
  have snap (r : ℝ) (some : ∃ j, r ≤ h j) :
      ∃ j, r ≤ h j ∧ (∀ i, r ≤ h i ↔ h j ≤ h i) ∧ R r ≤ R (h j) := by
    let S := univ.filter (fun i => r ≤ h i); obtain ⟨k, hk⟩ := some
    obtain ⟨j, mem, low⟩ := exists_min_image S h ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
    have above := (mem_filter.mp mem).2
    have same (i) : r ≤ h i ↔ h j ≤ h i :=
      ⟨fun hi => low i (mem_filter.mpr ⟨mem_univ _, hi⟩), fun hi => above.trans hi⟩
    refine ⟨j, above, same, ?_⟩; apply sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left _ (nn i)
    by_cases hi : r ≤ h i
    · simp [hi, (same i).1 hi, max_le_max_right _ above]
    · have hj : ¬h j ≤ h i := fun z => hi ((same i).2 z)
      simp [hi, hj]
  refine ⟨snap, ?_⟩
  obtain ⟨k, _, top⟩ := exists_max_image univ (fun i => R (h i)) univ_nonempty
  have hn i : 0 ≤ h i := (bids i).1.trans (bids i).2
  refine ⟨k,⟨⟨h k, hn k, rfl⟩, ?_⟩⟩; rintro _ ⟨r, _, rfl⟩
  by_cases sold : ∃ j, r ≤ h j
  · obtain ⟨j, _, _, le⟩ := snap r sold; exact le.trans (top j (mem_univ _))
  · have no (i : I) : ¬r ≤ h i := fun x => sold ⟨i, x⟩
    change revenue w h s r ≤ revenue w h s (h k); unfold revenue
    simp only [no, ite_false, mul_zero, sum_const_zero]
    apply sum_nonneg; intro i _; apply mul_nonneg (nn i); split_ifs
    · exact (hn k).trans (le_max_left ..)
    · exact le_rfl

/-- **Exact change in receipts and sharp downward-grid allowance.** For nonnegative reserves
$l≤r$, raising the reserve subtracts the old prices of auctions with $l≤h_i<r$ and adds the
price increase on those with $r≤h_i$. With nonnegative weights and nonnegative second bids,
receipts at the higher reserve exceed those at the lower by at most $(r-l)$ times the weight
still clearing at $r$. One positive-weight auction with a second bid at most $l$ and highest
bid at least $r$ attains the bound.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.5.1, p. 242, gives the single-sale
price. The exact finite change and tight mesh allowance are proved here. -/
theorem sweep {I : Type*} [Fintype I] (w h s : I → ℝ) (nn : ∀ i, 0 ≤ w i) (l r : ℝ)
    (lo : 0 ≤ l) (ord : l ≤ r) : let D := revenue w h s r - revenue w h s l
    D = (∑ i, if r ≤ h i then w i * (max r (s i) - max l (s i)) else 0)-
      (∑ i, if l ≤ h i ∧ h i < r then w i * max l (s i) else 0) ∧
      D ≤ (r - l) * (∑ i, if r ≤ h i then w i else 0) := by
  intro D; constructor
  · dsimp [D, revenue]; rw [← sum_sub_distrib,← sum_sub_distrib]; apply sum_congr rfl; intro i _
    by_cases a : r ≤ h i
    · simp [a, ord.trans a, lt_iff_not_ge]; ring
    · by_cases b : l ≤ h i <;> simp [a, b, lt_iff_not_ge]
  · dsimp [D, revenue]; rw [← sum_sub_distrib, mul_sum]; apply sum_le_sum; intro i _
    by_cases a : r ≤ h i
    · simp only [ite_eq_left a, ite_eq_left (ord.trans a)]; rw [← mul_sub, mul_comm (r - l)]
      apply mul_le_mul_of_nonneg_left _ (nn i); simp only [max_def]; split_ifs <;> linarith
    · rw [ite_eq_right a, ite_eq_right a, mul_zero, mul_zero]; split_ifs <;>
        linarith [mul_nonneg (nn i) (lo.trans (le_max_left l (s i)))]

end MathlibExt.GameTheory.EmpiricalReserveSweep
