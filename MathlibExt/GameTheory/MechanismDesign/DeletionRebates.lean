/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # Rebates from leave-one-out second prices -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DeletionRebates

open Finset

/-- **One bidder's leave-one-out rebate.** For a list $b$ of real bids and a natural number
$i$ (a zero-based index), erase the entry at index $i$ (if $i$ is out of range the list is left
intact), sort the remaining entries from largest to smallest, and divide the second entry of
the sorted list (its second-largest value, equal bids counted as separate entries) by the
length of $b$. If the sorted list has fewer than two entries, the value used is zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 16.2.3 and Theorem 16.2.6, pp. 290–292,
use report-independent terms in Groves payments. This particular redistribution is defined here. -/
def rebate (b : List ℝ) (i : ℕ) : ℝ := (
  (((b.eraseIdx i).mergeSort (fun x y => decide (x ≥ y)))[1]?.getD (0 : ℝ)) / (b.length : ℝ))

/-- **Own-report independence and incentive preservation.** For any list of real bids and any
in-range index $i$, replacing the entry at $i$ by any real $v$ leaves the rebate at $i$
unchanged. Hence, for reports $v$, $z$ and real utilities $U$, $V$, adding the rebate at $i$
for the list with $v$ to $U$ and the rebate at $i$ for the list with $z$ to $V$ (the rebate
added to both utilities) leaves the difference $U - V$ unchanged.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 16.2.6 and its proof, p. 292, give
truthfulness with own-report-independent Groves offsets. Independence for this deletion and
its utility-difference identity are proved here. -/
theorem independent (b : List ℝ) (i : Fin b.length) (v z U V : ℝ) :
    rebate (b.set i v) i = rebate b i ∧
    (U + rebate (b.set i v) i) - (V + rebate (b.set i z) i) = U - V := by
  have e (x : ℝ) : rebate (b.set i x) i = rebate b i := by
    simp [rebate, List.eraseIdx_set]
  rw [e v, e z]; exact ⟨rfl, by ring⟩

/-- **Exact total returned to the bidders.** Take a list of real bids in nonincreasing order,
with at least three entries, second bid $s$, third bid $t \ge 0$, and $N$ bidders. The two highest
ranked bidders each get $t/N$; every remaining bidder gets $s/N$. From second-price revenue
$s$ the seller therefore retains $2(s-t)/N$. The mechanism runs no deficit and returns at
least the fraction $(N-2)/N$ of revenue, with equality in the lower bound when $t=0$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Figure 16.2, p. 290, and Theorem 16.2.6, p. 292, allows an offset
independent of the bidder's report. The accounting and revenue fraction are proved here. -/
theorem accounting (a s t : ℝ) (tail : List ℝ) (sorted : (a::s::t::tail).Pairwise (· ≥ ·))
    (nonneg : 0 ≤ t) : let b := a::s::t::tail; let N := (b.length : ℝ)
    (∀ i : Fin b.length, rebate b i = (if i.val < 2 then t else s) / N) ∧
    let R := ∑ i : Fin b.length, rebate b i
    s - R=2 * (s - t) / N ∧ R ≤ s ∧ (N - 2) * s / N ≤ R ∧ (t=0 → R=(N - 2) * s / N) := by
  intro b N
  have den : 0 < N := by dsimp [N, b]; positivity
  have order : t ≤ s := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 t (by simp)
  have e (i : Fin b.length) : rebate b i = (if i.val < 2 then t else s) / N := by
    dsimp only [rebate]; rw [List.mergeSort_eq_self (· ≥ ·) (List.Pairwise.eraseIdx _ sorted)]
    rw [List.getElem?_eraseIdx]; by_cases k : i.val < 2
    · simp [b, N, k, show ¬ 1 < i.val by omega]
    · simp [b, N, k, show 1 < i.val by omega]
  refine ⟨e, ?_⟩; intro R
  have tot : R = (2 * t + (N - 2) * s) / N := by
    change (∑ i : Fin (tail.length + 1 + 1 + 1), rebate b i) = _
    simp_rw [e]; rw [← sum_div, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [N, b, Fin.val_succ]; ring
  rw [tot]; constructor
  · field_simp; ring
  constructor
  · apply (div_le_iff₀ den).2; nlinarith
  constructor
  · exact (div_le_div_iff_of_pos_right den).2 (by linarith)
  · rintro rfl; ring

/-- **The worst returned fraction occurs with exactly two positive bids.** For a population
of $n+3$ bidders take the two leading bids equal to one and all others zero. The auction
collects one unit, and the sum returned is exactly $(n+1)/(n+3)$. Thus no larger uniform
fraction of revenue is guaranteed for this redistribution at the same population size.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 16.2.6, p. 292, concerns incentives.
The profile witnessing sharpness for these rebates is constructed here. -/
theorem sharp (n : ℕ) : let b := (1 : ℝ)::1::0::List.replicate n 0
    (∑ i : Fin b.length, rebate b i) = ((n : ℝ) + 1) / (n + 3) := by
  intro b
  have h : b.Pairwise (· ≥ ·) := by simp [b, List.pairwise_cons]
  have e := (accounting 1 1 0 (List.replicate n 0) h le_rfl).2.2.2.2 rfl
  convert e using 1; simp; ring

end MathlibExt.GameTheory.DeletionRebates
