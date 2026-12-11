/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Mechanisms.Vickrey
public import MathlibExt.Probability.Statistics.Measurement.Scales
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The Vickrey winner and price as order statistics

For bids `b : Fin n → ℝ`, the second-price auction of
`MathlibExt.GameTheory.Mechanisms.Vickrey` gives the item to `vickreyWinner b`, the least index
among the highest bids, at the price `vickreyPrice b`, the highest other bid. This file
characterizes the winner and relates the winning bid and the price to the order statistics
`orderStatistic b k` of `MathlibExt.Probability.Statistics.Measurement` (`k` is `0`-based, ties
counted with multiplicity):

* `vickreyWinner_eq_iff`: bidder `i` wins exactly when its bid is maximal and every bidder of
  smaller index bids strictly less; `vickreyWinner_eq_of_forall_lt`: a strictly highest bid wins.
* `measurableSet_vickreyWinner_eq`: the bid profiles at which a given bidder wins form a
  measurable set.
* `vickreyPrice_le_iff`: with `n ≥ 2` bidders, the price is at most `t` exactly when every bid
  other than the winner's is.
* `vickreyPrice_eq_orderStatistic`: with `n ≥ 2` bidders, the price is the second-highest bid,
  the order statistic of index `n - 2`.
* `apply_vickreyWinner_eq_orderStatistic`: the winning bid is the highest bid, the order
  statistic of index `n - 1`.

## References

* W. Vickrey, "Counterspeculation, auctions, and competitive sealed tenders", *J. Finance* 16
  (1961), 8–37.
* V. Krishna, *Auction Theory*, 2nd ed., Academic Press, 2010, Chapter 2 (the second-price
  payment as the second-highest value).
-/

@[expose] public section

open Finset MathlibExt.Probability.Statistics.Measurement

namespace MathlibExt.GameTheory.MechanismDesign

variable {n : ℕ}

section Winner

/-- If every other bid is strictly below bid `i`, then `i` wins (whatever the tie-break). -/
theorem vickreyWinner_eq_of_forall_lt [Nonempty (Fin n)] {b : Fin n → ℝ} {i : Fin n}
    (h : ∀ j, j ≠ i → b j < b i) : vickreyWinner b = i := by
  by_contra hne
  exact absurd (vickreyWinner_max b i) (not_le.2 (h _ hne))

/-- **The winner of the least-index tie-break.** Bidder `i` is `vickreyWinner b` exactly when
its bid is maximal and every bidder of smaller index bids strictly less. -/
theorem vickreyWinner_eq_iff [Nonempty (Fin n)] (b : Fin n → ℝ) (i : Fin n) :
    vickreyWinner b = i ↔ (∀ j, b j ≤ b i) ∧ ∀ j, j < i → b j < b i := by
  constructor
  · rintro rfl
    refine ⟨vickreyWinner_max b, fun j hj => lt_of_not_ge fun hge => ?_⟩
    have hmem : j ∈ univ.filter (fun k => ∀ l, b l ≤ b k) :=
      mem_filter.2 ⟨mem_univ _, fun l => (vickreyWinner_max b l).trans hge⟩
    have hle : vickreyWinner b ≤ j := Finset.min'_le _ j hmem
    exact absurd hj (not_lt.2 hle)
  · rintro ⟨hmax, hlt⟩
    have hmem : i ∈ univ.filter (fun k => ∀ l, b l ≤ b k) := mem_filter.2 ⟨mem_univ _, hmax⟩
    have hle : vickreyWinner b ≤ i := Finset.min'_le _ i hmem
    rcases hle.lt_or_eq with h | h
    · exact absurd (vickreyWinner_max b i) (not_le.2 (hlt _ h))
    · exact h

/-- The bid profiles at which bidder `i` wins form a measurable set. -/
theorem measurableSet_vickreyWinner_eq [Nonempty (Fin n)] (i : Fin n) :
    MeasurableSet {b : Fin n → ℝ | vickreyWinner b = i} := by
  simp_rw [vickreyWinner_eq_iff]
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)

end Winner

section OrderStatistics

/-- The weak-count criterion for `orderStatistic`: the order statistic of `0`-based index `i` is
at most `t` exactly when at least `i + 1` values are. -/
private theorem orderStatistic_le_iff_card (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    orderStatistic x i ≤ t ↔ (i : ℕ) + 1 ≤ (univ.filter fun j => x j ≤ t).card := by
  have hcard : (univ.filter fun j => x j ≤ t).card =
      (univ.filter fun j => orderStatistic x j ≤ t).card :=
    card_equiv (Tuple.sort x).symm fun j => by
      simp only [mem_filter, mem_univ, true_and]
      simp only [orderStatistic, Equiv.apply_symm_apply]
  rw [hcard, Nat.succ_le_iff]
  exact (Tuple.lt_card_le_iff_apply_le_of_monotone (monotone_orderStatistic x)).symm

private theorem card_univ_erase (w : Fin n) : (univ.erase w).card = n - 1 := by
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- With `n ≥ 2` bidders, the Vickrey price is at most `t` exactly when every bid other than
the winner's is at most `t`. -/
theorem vickreyPrice_le_iff [Nonempty (Fin n)] (hn : 2 ≤ n) (b : Fin n → ℝ) (t : ℝ) :
    vickreyPrice b ≤ t ↔ ∀ j, j ≠ vickreyWinner b → b j ≤ t := by
  have hne : ((univ.erase (vickreyWinner b)).image b).Nonempty := by
    refine Nonempty.image ?_ b
    rw [← card_pos, card_univ_erase]
    omega
  unfold vickreyPrice
  rw [dite_eq_left hne, max'_le_iff]
  constructor
  · intro h j hj
    exact h _ (mem_image.2 ⟨j, mem_erase.2 ⟨hj, mem_univ _⟩, rfl⟩)
  · intro h y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
    exact h j (mem_erase.1 hj).1

/-- Count criterion for the Vickrey price: with `n ≥ 2` bidders, the price is at most `t`
exactly when at least `n - 1` bids are at most `t`. -/
private theorem vickreyPrice_le_iff_card [Nonempty (Fin n)] (hn : 2 ≤ n) (b : Fin n → ℝ)
    (t : ℝ) : vickreyPrice b ≤ t ↔ n - 1 ≤ (univ.filter fun j => b j ≤ t).card := by
  rw [vickreyPrice_le_iff hn]
  constructor
  · intro h
    rw [← card_univ_erase (vickreyWinner b)]
    exact card_le_card fun j hj => mem_filter.2 ⟨mem_univ _, h j (mem_erase.1 hj).1⟩
  · intro h j hj
    by_contra hlt
    rw [not_le] at hlt
    have hsub : (univ.filter fun k => b k ≤ t) ⊆ (univ.erase (vickreyWinner b)).erase j := by
      intro k hk
      have hk' : b k ≤ t := (mem_filter.1 hk).2
      refine mem_erase.2 ⟨fun hkj => ?_, mem_erase.2 ⟨fun hkw => ?_, mem_univ _⟩⟩
      · rw [hkj] at hk'
        linarith
      · rw [hkw] at hk'
        linarith [vickreyWinner_max b j]
    have hc := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.2 ⟨hj, mem_univ _⟩), card_univ_erase] at hc
    omega

/-- **The Vickrey price is the second-highest bid.** With `n ≥ 2` bidders, the price
`vickreyPrice b` of the second-price auction is the order statistic of `0`-based index `n - 2`
of the bids, the second largest bid counted with multiplicity (ties included). -/
theorem vickreyPrice_eq_orderStatistic [Nonempty (Fin n)] (hn : 2 ≤ n) (b : Fin n → ℝ) :
    vickreyPrice b = orderStatistic b ⟨n - 2, by omega⟩ := by
  apply le_antisymm
  · rw [vickreyPrice_le_iff_card hn]
    have h := (orderStatistic_le_iff_card b ⟨n - 2, by omega⟩ _).1 le_rfl
    simp only at h
    omega
  · rw [orderStatistic_le_iff_card]
    have h := (vickreyPrice_le_iff_card hn b _).1 le_rfl
    simp only
    omega

/-- **The winning bid is the highest order statistic.** The bid of the winner
`vickreyWinner b` (the least index among the highest bids) is the order statistic of `0`-based
index `n - 1`, the largest bid. -/
theorem apply_vickreyWinner_eq_orderStatistic [Nonempty (Fin n)] (b : Fin n → ℝ) :
    b (vickreyWinner b) =
      orderStatistic b ⟨n - 1, Nat.sub_lt (Fin.pos_iff_nonempty.2 ‹_›) one_pos⟩ := by
  apply le_antisymm
  · have hk : b (vickreyWinner b) =
        orderStatistic b ((Tuple.sort b).symm (vickreyWinner b)) := by
      simp only [orderStatistic, Equiv.apply_symm_apply]
    rw [hk]
    apply monotone_orderStatistic
    rw [Fin.le_iff_val_le_val]
    have := ((Tuple.sort b).symm (vickreyWinner b)).isLt
    simp only
    omega
  · exact vickreyWinner_max b _

end OrderStatistics

end MathlibExt.GameTheory.MechanismDesign
