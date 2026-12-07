/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Relation
public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionDemand
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The ascending ε-auction for gross substitutes valuations

A state of the auction records the bundle each bidder holds and, for every item, a natural
number of price ticks; the public price of item `j` is `ε * ticks j`. A bidder faces
personalized ask prices: the public price on items it holds and the public price plus `ε` on
every other item. A bid by bidder `i` names a bundle `D` that contains its held bundle and is
demanded at its ask prices; each newly acquired item gains one tick and is taken from its
previous holder. The auction may stop once every bidder's held bundle is demanded at its own
ask prices.

The invariant `AscendingAuction.Valid` says that held bundles are disjoint, that an item with a
positive price is held, and that each held bundle extends to a demanded bundle at the current
ask prices. For gross substitutes valuations every bid preserves it, whichever tied demanded
bundle the bidder chooses (`AscendingAuction.valid_of_step`). For normalized monotone
valuations and `ε > 0` every price in a valid state stays at most `∑ i, v i univ`, so the number
of ticks is bounded and no run through valid states is infinite
(`AscendingAuction.wellFounded_step`). For normalized monotone gross substitutes valuations every
run from the initial state stays valid, so every such run terminates.
A non-terminal valid state always admits a bid, so a terminal valid state is reachable from the
initial state (`AscendingAuction.exists_reachable_terminal`). At such a state the allocation is
an `ε`-equilibrium (`AscendingAuction.terminal_demand`), and its welfare is within
`ε * card M` of every feasible allocation (`AscendingAuction.sum_le_sum_held_add`). This
counts items, not bidders: the `nε` welfare bound printed in Theorem 11.30 does not hold
when `n` is the number of bidders. With one bidder, three items each worth `1` additively and
`ε = 2`, the initial empty allocation is already terminal; giving the bidder all items gains `3`.

## Main statements

* `AscendingAuction.valid_of_step`: gross substitutes preserve the invariant along every bid.
* `AscendingAuction.wellFounded_step`: no infinite run from a valid state.
* `AscendingAuction.exists_reachable_terminal`: a terminal valid state is reachable.
* `AscendingAuction.terminal_demand`: the `ε`-equilibrium inequality at termination.
* `AscendingAuction.sum_le_sum_held_add`: the welfare error is at most `ε` per item.
* `exists_approxEquilibrium_of_isGrossSubstitutes`: an `ε`-equilibrium with bounded prices.

## References

* Liad Blumrosen and Noam Nisan, "Combinatorial Auctions", Chapter 11 of *Algorithmic Game
  Theory*, Cambridge University Press, 2007: §11.7.1, Definitions 11.28–11.29, Figure 11.3,
  Theorem 11.30 (approximate equilibrium) and Claim 11.31 (the demand invariant).
* Faruk Gul and Ennio Stacchetti, "Walrasian Equilibrium with Gross Substitutes", *Journal of
  Economic Theory* 87 (1999), 95–124, §3.
* Alexander S. Kelso Jr. and Vincent P. Crawford, "Job Matching, Coalition Formation, and
  Gross Substitutes", *Econometrica* 50 (1982), 1483–1504.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

namespace AscendingAuction

open Finset

variable {ι M : Type*}

/-- **Auction state.** The bundle held by each bidder and the number of price ticks of each
item. -/
structure State (ι M : Type*) where
  /-- The bundle currently held by each bidder. -/
  held : ι → Finset M
  /-- The number of `ε` increments already applied to each item price. -/
  ticks : M → ℕ

/-- **Initial state.** No bidder holds anything and every price is zero. -/
def initial : State ι M := ⟨fun _ => ∅, fun _ => 0⟩

/-- **Public price.** Item `j` costs `ε` times its number of ticks. -/
def price (ε : ℝ) (s : State ι M) (j : M) : ℝ := ε * s.ticks j

variable [DecidableEq M]

/-- **Personalized ask price.** Bidder `i` pays the public price for items it holds and the
public price plus `ε` for every other item. -/
def askPrice (ε : ℝ) (s : State ι M) (i : ι) (j : M) : ℝ :=
  price ε s j + if j ∈ s.held i then 0 else ε

/-- **Termination condition.** Every bidder's held bundle is demanded at its ask prices. -/
def IsTerminal (v : ι → Finset M → ℝ) (ε : ℝ) (s : State ι M) : Prop :=
  ∀ i, s.held i ∈ demand (v i) (askPrice ε s i)

/-- **Auction invariant.** Held bundles are pairwise disjoint, every item with a positive
number of ticks is held by some bidder, and every held bundle is contained in a bundle that
its holder demands at its current ask prices. -/
structure Valid (v : ι → Finset M → ℝ) (ε : ℝ) (s : State ι M) : Prop where
  /-- Held bundles are pairwise disjoint. -/
  disjoint : Set.univ.PairwiseDisjoint s.held
  /-- An item that has been bid on is held. -/
  held_of_ticks_ne_zero : ∀ j, s.ticks j ≠ 0 → ∃ i, j ∈ s.held i
  /-- Each held bundle extends to a demanded bundle at the holder's ask prices. -/
  exists_demand_superset : ∀ i, ∃ D ∈ demand (v i) (askPrice ε s i), s.held i ⊆ D

variable {v : ι → Finset M → ℝ} {ε : ℝ}

theorem askPrice_nonneg (hε : 0 ≤ ε) (s : State ι M) (i : ι) (j : M) :
    0 ≤ askPrice ε s i j := by
  unfold askPrice price
  have := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) (s.ticks j))
  split_ifs <;> linarith

/-- With finitely many items, the initial state is valid for every valuation profile and tick. -/
theorem valid_initial [Finite M] (v : ι → Finset M → ℝ) (ε : ℝ) :
    Valid v ε (initial : State ι M) := by
  have := Fintype.ofFinite M
  refine ⟨?_, by simp [initial], fun i => ?_⟩
  · intro a _ b _ _
    simp [Function.onFun, initial]
  · obtain ⟨D, hD⟩ := demand_nonempty (v i) (askPrice ε initial i)
    exact ⟨D, hD, by simp [initial]⟩

variable [DecidableEq ι]

/-- **A bid.** Bidder `i` takes the bundle `D`; every item of `D` it did not hold gains one
tick and is removed from the bundles of the other bidders. -/
def bid (s : State ι M) (i : ι) (D : Finset M) : State ι M where
  held k := if k = i then D else s.held k \ D
  ticks j := if j ∈ D \ s.held i then s.ticks j + 1 else s.ticks j

/-- **One auction round.** Some bidder `i` bids for a bundle `D` that strictly contains its
held bundle and is demanded at its ask prices. Any such tied bundle may be chosen. -/
def Step (v : ι → Finset M → ℝ) (ε : ℝ) (s t : State ι M) : Prop :=
  ∃ i D, D ∈ demand (v i) (askPrice ε s i) ∧ s.held i ⊆ D ∧ D ≠ s.held i ∧ t = bid s i D

/-- **Potential.** The total number of price ticks. -/
def potential [Fintype M] (s : State ι M) : ℕ := ∑ j, s.ticks j

/-- The bidder who bids faces unchanged ask prices afterwards. -/
theorem askPrice_bid_self {s : State ι M} {i : ι} {D : Finset M} (hsub : s.held i ⊆ D) :
    askPrice ε (bid s i D) i = askPrice ε s i := by
  funext j
  simp only [askPrice, price, bid, ↓reduceIte]
  by_cases h1 : j ∈ s.held i
  · simp [h1, hsub h1]
  · by_cases h2 : j ∈ D
    · simp [h1, h2]
      ring
    · simp [h1, h2]

/-- Another bidder's ask prices weakly increase after a bid. -/
theorem askPrice_le_askPrice_bid {s : State ι M} {i k : ι} {D : Finset M} (hki : k ≠ i)
    (hε : 0 ≤ ε) : askPrice ε s k ≤ askPrice ε (bid s i D) k := by
  intro j
  simp only [askPrice, price, bid, hki, ↓reduceIte]
  by_cases h1 : j ∈ D \ s.held i
  · have hjD : j ∈ D := (mem_sdiff.1 h1).1
    have : j ∉ s.held k \ D := fun h => (mem_sdiff.1 h).2 hjD
    simp only [h1, this, ↓reduceIte]
    push_cast
    split_ifs <;> linarith
  · simp only [h1, ↓reduceIte]
    by_cases h2 : j ∈ s.held k \ D
    · simp [h2, (mem_sdiff.1 h2).1]
    · simp only [h2, ↓reduceIte]
      split_ifs <;> linarith

/-- Another bidder's ask prices are unchanged on the items it keeps after a bid. -/
theorem askPrice_bid_of_mem {s : State ι M} {i k : ι} {D : Finset M} (hki : k ≠ i) {j : M}
    (hj : j ∈ s.held k \ D) : askPrice ε (bid s i D) k j = askPrice ε s k j := by
  have hjD : j ∉ D := (mem_sdiff.1 hj).2
  have hjk : j ∈ s.held k := (mem_sdiff.1 hj).1
  simp [askPrice, price, bid, hki, hjD, hj, hjk]

/-- **Bids preserve the invariant.** For gross substitutes valuations and `0 ≤ ε`, a bid from
a valid state for any demanded superset of the bidder's holdings leaves the next state valid.
The demanded-extension invariant is Claim 11.31 of Blumrosen and Nisan (2007), §11.7.1. -/
theorem valid_bid (hε : 0 ≤ ε) (hgs : ∀ i, IsGrossSubstitutes (v i)) {s : State ι M}
    (hs : Valid v ε s) {i : ι} {D : Finset M} (hD : D ∈ demand (v i) (askPrice ε s i))
    (hsub : s.held i ⊆ D) : Valid v ε (bid s i D) where
  disjoint := by
    intro a _ b _ hab
    simp only [Function.onFun, bid]
    split_ifs with ha hb hb
    · exact absurd (ha.trans hb.symm) hab
    · exact disjoint_sdiff
    · exact sdiff_disjoint
    · exact (hs.disjoint (Set.mem_univ a) (Set.mem_univ b) hab).mono sdiff_subset sdiff_subset
  held_of_ticks_ne_zero := by
    intro j hj
    by_cases h1 : j ∈ D \ s.held i
    · exact ⟨i, by simp [bid, (mem_sdiff.1 h1).1]⟩
    · have hj' : s.ticks j ≠ 0 := by
        simpa only [bid, h1, ↓reduceIte] using hj
      obtain ⟨k, hk⟩ := hs.held_of_ticks_ne_zero j hj'
      by_cases hjD : j ∈ D
      · exact ⟨i, by simp [bid, hjD]⟩
      · by_cases hki : k = i
        · subst hki
          exact absurd (hsub hk) hjD
        · exact ⟨k, by simp [bid, hki, hk, hjD]⟩
  exists_demand_superset k := by
    by_cases hki : k = i
    · subst hki
      refine ⟨D, ?_, by simp [bid]⟩
      rw [askPrice_bid_self hsub]
      exact hD
    · obtain ⟨Dk, hDk, hSk⟩ := hs.exists_demand_superset k
      obtain ⟨T, hT, hTsub⟩ := hgs k _ _ (askPrice_nonneg hε s k)
        (askPrice_le_askPrice_bid hki hε) Dk hDk
      refine ⟨T, hT, ?_⟩
      intro j hj
      have hj' : j ∈ s.held k \ D := by simpa [bid, hki] using hj
      exact hTsub j (hSk (mem_sdiff.1 hj').1) (askPrice_bid_of_mem hki hj').symm

/-- **One legal step preserves validity** when `ε` is nonnegative and all bidders have
gross substitutes valuations, including when demand is tied. -/
theorem valid_of_step (hε : 0 ≤ ε) (hgs : ∀ i, IsGrossSubstitutes (v i)) {s t : State ι M}
    (hs : Valid v ε s) (hst : Step v ε s t) : Valid v ε t := by
  obtain ⟨i, D, hD, hsub, -, rfl⟩ := hst
  exact valid_bid hε hgs hs hD hsub

/-- Every bid strictly increases the total number of ticks. -/
theorem potential_lt_of_step [Fintype M] {s t : State ι M} (hst : Step v ε s t) :
    potential s < potential t := by
  obtain ⟨i, D, -, hsub, hne, rfl⟩ := hst
  obtain ⟨j, hjD, hji⟩ : ∃ j ∈ D, j ∉ s.held i := by
    by_contra h
    push Not at h
    exact hne (Subset.antisymm h hsub)
  refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, mem_univ j, ?_⟩
  · simp only [bid]
    split_ifs <;> omega
  · simp [bid, hjD, hji]

/-- A nonterminal valid state admits a bid. -/
theorem exists_step_of_not_isTerminal {s : State ι M} (hs : Valid v ε s)
    (ht : ¬IsTerminal v ε s) : ∃ t, Step v ε s t := by
  simp only [IsTerminal, not_forall] at ht
  obtain ⟨i, hi⟩ := ht
  obtain ⟨D, hD, hsub⟩ := hs.exists_demand_superset i
  refine ⟨bid s i D, i, D, hD, hsub, ?_, rfl⟩
  rintro rfl
  exact hi hD

omit [DecidableEq ι] in
/-- **Bounded prices.** For finite bidders and items with normalized monotone valuations,
every public item price in a valid state is at most the sum of the grand-bundle values. -/
theorem price_le [Fintype ι] [Fintype M] (hnorm : ∀ i, v i ∅ = 0)
    (hmono : ∀ i, Monotone (v i)) {s : State ι M} (hs : Valid v ε s) (j : M) :
    price ε s j ≤ ∑ i, v i univ := by
  have hnonneg : ∀ i, 0 ≤ v i univ := fun i =>
    (hnorm i).symm.le.trans (hmono i (empty_subset _))
  by_cases hj : s.ticks j = 0
  · simpa [price, hj] using Finset.sum_nonneg (fun i (_ : i ∈ univ) => hnonneg i)
  · obtain ⟨k, hk⟩ := hs.held_of_ticks_ne_zero j hj
    obtain ⟨D, hD, hsub⟩ := hs.exists_demand_superset k
    have hjD := hsub hk
    have h := hD (D.erase j)
    have hsplit := Finset.add_sum_erase D (askPrice ε s k) hjD
    have hask : askPrice ε s k j = price ε s j := by simp [askPrice, hk]
    have h0 : 0 ≤ v k (D.erase j) := (hnorm k).symm.le.trans (hmono k (empty_subset _))
    have h1 : v k D ≤ v k univ := hmono k (subset_univ _)
    have h2 : v k univ ≤ ∑ i, v i univ :=
      Finset.single_le_sum (fun i (_ : i ∈ univ) => hnonneg i) (mem_univ k)
    linarith

omit [DecidableEq ι] in
/-- **Bounded potential.** For finite bidders and items, normalized monotone valuations and `ε > 0`,
one natural number bounds the total tick count of every valid state. -/
theorem exists_potential_le [Finite ι] [Fintype M] (hε : 0 < ε) (hnorm : ∀ i, v i ∅ = 0)
    (hmono : ∀ i, Monotone (v i)) :
    ∃ N, ∀ s : State ι M, Valid v ε s → potential s ≤ N := by
  have := Fintype.ofFinite ι
  obtain ⟨K, hK⟩ := exists_nat_gt ((∑ i, v i univ) / ε)
  have hK' : (∑ i, v i univ) < ε * K := by
    rw [div_lt_iff₀ hε] at hK
    linarith
  refine ⟨Fintype.card M * K, fun s hs => ?_⟩
  have hlt : ∀ j, s.ticks j ≤ K := by
    intro j
    by_contra h
    push Not at h
    have h1 := price_le hnorm hmono hs j
    have h2 : ε * (K : ℝ) ≤ ε * (s.ticks j : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h.le) hε.le
    unfold price at h1
    linarith
  calc potential s = ∑ j, s.ticks j := rfl
    _ ≤ ∑ _j : M, K := Finset.sum_le_sum (fun j _ => hlt j)
    _ = Fintype.card M * K := by simp

/-- **Termination for every tie choice.** For normalized monotone valuations and `ε > 0`,
there is no infinite sequence of bids through valid states, whatever bidder moves and
whichever demanded superset it chooses. -/
theorem wellFounded_step [Finite ι] [Finite M] (hε : 0 < ε) (hnorm : ∀ i, v i ∅ = 0)
    (hmono : ∀ i, Monotone (v i)) :
    WellFounded (fun t s : {s : State ι M // Valid v ε s} => Step v ε s.1 t.1) := by
  have := Fintype.ofFinite M
  obtain ⟨N, hN⟩ := exists_potential_le hε hnorm hmono
  refine Subrelation.wf (fun {t s} hst => ?_)
    (InvImage.wf (fun s : {s : State ι M // Valid v ε s} => N - potential s.1) wellFounded_lt)
  change N - potential t.1 < N - potential s.1
  have h1 := potential_lt_of_step hst
  have h2 := hN t.1 t.2
  omega

/-- **The auction reaches a terminal state.** For normalized monotone gross substitutes
valuations and `ε > 0`, from every valid state some sequence of bids reaches a terminal valid
state. -/
theorem exists_reachable_terminal [Finite ι] [Finite M] (hε : 0 < ε)
    (hnorm : ∀ i, v i ∅ = 0) (hmono : ∀ i, Monotone (v i))
    (hgs : ∀ i, IsGrossSubstitutes (v i)) {s : State ι M} (hs : Valid v ε s) :
    ∃ t, Relation.ReflTransGen (Step v ε) s t ∧ Valid v ε t ∧ IsTerminal v ε t := by
  suffices h : ∀ x : {s : State ι M // Valid v ε s},
      ∃ t, Relation.ReflTransGen (Step v ε) x.1 t ∧ Valid v ε t ∧ IsTerminal v ε t from
    h ⟨s, hs⟩
  intro x
  induction x using (wellFounded_step hε hnorm hmono).induction with
  | _ x ih =>
    by_cases ht : IsTerminal v ε x.1
    · exact ⟨x.1, .refl, x.2, ht⟩
    · obtain ⟨t, hst⟩ := exists_step_of_not_isTerminal x.2 ht
      obtain ⟨u, hu, huv, hut⟩ := ih ⟨t, valid_of_step hε.le hgs x.2 hst⟩ hst
      exact ⟨u, .head hst hu, huv, hut⟩

omit [DecidableEq ι] in
/-- The ask prices of a bundle are its public prices plus `ε` per item not held. -/
theorem sum_askPrice (ε : ℝ) (s : State ι M) (i : ι) (T : Finset M) :
    ∑ j ∈ T, askPrice ε s i j = ∑ j ∈ T, price ε s j + ε * (T \ s.held i).card := by
  simp only [askPrice, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, zero_add, nsmul_eq_mul,
    sdiff_eq_filter, mul_comm]

omit [DecidableEq ι] in
theorem sum_askPrice_held (ε : ℝ) (s : State ι M) (i : ι) :
    ∑ j ∈ s.held i, askPrice ε s i j = ∑ j ∈ s.held i, price ε s j :=
  Finset.sum_congr rfl (fun j hj => by simp [askPrice, hj])

omit [DecidableEq ι] in
/-- **`ε`-equilibrium at termination.** Every bundle `T` yields bidder `i` at most its held
surplus at public prices plus `ε` for each item of `T` it does not hold. -/
theorem terminal_demand {s : State ι M} (ht : IsTerminal v ε s) (i : ι) (T : Finset M) :
    v i T - ∑ j ∈ T, price ε s j - ε * (T \ s.held i).card ≤
      v i (s.held i) - ∑ j ∈ s.held i, price ε s j := by
  have h := ht i T
  rw [sum_askPrice, sum_askPrice_held] at h
  linarith

omit [DecidableEq ι] in
/-- Over pairwise disjoint bundles, summing per-bundle sums is summing over their union. -/
private theorem sum_sum_of_pairwiseDisjoint [Fintype ι] {A : ι → Finset M}
    (hA : Set.univ.PairwiseDisjoint A) (f : M → ℝ) :
    ∑ i, ∑ j ∈ A i, f j = ∑ j ∈ univ.biUnion A, f j := by
  rw [Finset.sum_biUnion]
  rwa [Finset.coe_univ]

omit [DecidableEq ι] in
/-- **Welfare error at most `ε` per item.** At a terminal valid state with `0 ≤ ε`, the held
allocation has welfare at least that of every feasible allocation minus `ε * card M`. -/
theorem sum_le_sum_held_add [Fintype ι] [Fintype M] (hε : 0 ≤ ε) {s : State ι M}
    (hs : Valid v ε s) (ht : IsTerminal v ε s) (T : ι → Finset M)
    (hT : Set.univ.PairwiseDisjoint T) :
    ∑ i, v i (T i) ≤ ∑ i, v i (s.held i) + ε * Fintype.card M := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ univ) => terminal_demand ht i (T i))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  have hp0 : ∀ j, 0 ≤ price ε s j := fun j => mul_nonneg hε (Nat.cast_nonneg _)
  have hp1 : ∑ i, ∑ j ∈ T i, price ε s j ≤ ∑ j, price ε s j := by
    rw [sum_sum_of_pairwiseDisjoint hT]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hp0 j)
  have hp2 : ∑ i, ∑ j ∈ s.held i, price ε s j = ∑ j, price ε s j := by
    rw [sum_sum_of_pairwiseDisjoint hs.disjoint]
    refine Finset.sum_subset (subset_univ _) (fun j _ hj => ?_)
    have h0 : s.ticks j = 0 := by
      by_contra hne
      obtain ⟨i, hi⟩ := hs.held_of_ticks_ne_zero j hne
      exact hj (mem_biUnion.2 ⟨i, mem_univ i, hi⟩)
    simp [price, h0]
  have hc : ∑ i, (T i \ s.held i).card ≤ Fintype.card M := by
    calc ∑ i, (T i \ s.held i).card ≤ ∑ i, (T i).card :=
          Finset.sum_le_sum (fun i _ => card_le_card sdiff_subset)
      _ = (univ.biUnion T).card := by
          rw [card_biUnion]
          rwa [Finset.coe_univ]
      _ ≤ Fintype.card M := card_le_univ _
  have hc' : ε * ∑ i, ((T i \ s.held i).card : ℝ) ≤ ε * Fintype.card M :=
    mul_le_mul_of_nonneg_left (by
      have := (Nat.cast_le (α := ℝ)).2 hc
      push_cast at this
      exact this) hε
  linarith

end AscendingAuction

open AscendingAuction Finset

variable {ι M : Type*}

/-- **Approximate equilibrium from the ascending auction.** For finite bidders and items,
normalized monotone gross substitutes valuations and `ε > 0`, there exist a feasible
allocation `A` and prices `p` in `[0, ∑ i, v i univ]` such that unallocated items are free,
each bidder's bundle is demanded up to `ε` per item it does not hold, and `A` has welfare
within `ε * card M` of every feasible allocation. This is Definition 11.29 and the equilibrium
conclusion of Theorem 11.30 in Blumrosen and Nisan (2007), §11.7.1; the welfare estimate
counts items rather than bidders. -/
theorem exists_approxEquilibrium_of_isGrossSubstitutes [Fintype ι] [Fintype M] [DecidableEq M]
    (v : ι → Finset M → ℝ) (hnorm : ∀ i, v i ∅ = 0) (hmono : ∀ i, Monotone (v i))
    (hgs : ∀ i, IsGrossSubstitutes (v i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : ι → Finset M) (p : M → ℝ), Set.univ.PairwiseDisjoint A ∧
      (∀ j, 0 ≤ p j ∧ p j ≤ ∑ i, v i univ) ∧ (∀ j, (∀ i, j ∉ A i) → p j = 0) ∧
      (∀ i T, v i T - ∑ j ∈ T, p j - ε * (T \ A i).card ≤ v i (A i) - ∑ j ∈ A i, p j) ∧
      ∀ T : ι → Finset M, Set.univ.PairwiseDisjoint T →
        ∑ i, v i (T i) ≤ ∑ i, v i (A i) + ε * Fintype.card M := by
  classical
  obtain ⟨s, -, hs, ht⟩ := exists_reachable_terminal hε hnorm hmono hgs (valid_initial v ε)
  refine ⟨s.held, price ε s, hs.disjoint, fun j => ⟨mul_nonneg hε.le (Nat.cast_nonneg _),
    price_le hnorm hmono hs j⟩, fun j hj => ?_, terminal_demand ht,
    fun T hT => sum_le_sum_held_add hε.le hs ht T hT⟩
  have h0 : s.ticks j = 0 := by
    by_contra hne
    obtain ⟨i, hi⟩ := hs.held_of_ticks_ne_zero j hne
    exact hj i hi
  simp [price, h0]

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
