/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.QuasilinearMechanism
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Second-price auctions with personalized reserves

Bidder `i` of `Fin n` has its own reserve `r i`. Two second-price auctions use these reserves,
and they are different mechanisms.

* **Eager reserves** (`eagerReserve`): first discard every bidder whose bid is below its own
  reserve, then run the Vickrey auction among the survivors; the winner pays the larger of its
  reserve and the highest surviving rival bid (its reserve alone if no rival survives). This is
  the single-item case of the VCG mechanism with bidder-specific reserve prices `VCG_r` of
  Hartline and Roughgarden (2009, §2), and the VCG mechanism with eager reserves of
  Dhangwatnotai, Roughgarden and Yan (2015, §2.2). Discarding is implemented by replacing a
  discarded bid with `-1` (`filteredBid`) and running the existing `vickreyWinner` /
  `vickreyPrice` on the result; `-1` is below every surviving bid only when the reserves are
  nonnegative, and every theorem about the eager auction below assumes `0 ≤ r`.
* **Lazy reserves** (`lazyReserve`): run the Vickrey auction on all bids, then sell to the
  Vickrey winner only if it clears its own reserve, at the larger of that reserve and the
  Vickrey price. This is the single-item VCG mechanism with lazy reserves of Dhangwatnotai,
  Roughgarden and Yan (2015, §2.2).

With one common nonnegative reserve the two coincide (`eagerReserve_const_alloc_eq_lazy`,
`eagerReserve_const_pay_eq_lazy`; Dhangwatnotai, Roughgarden and Yan 2015, proof of
Corollary 3.4); this common mechanism is the second-price auction with an anonymous reserve
(`anonymousReserve`). With personalized reserves they differ (see the tests: bids `(5, 8)`,
reserves `(2, 10)`).

Only the mechanisms and their incentive properties are formalized here; revenue guarantees for
monopoly reserves (Hartline and Roughgarden 2009, Theorem 3.7) are not.

## Main results

* `PersonalizedReserve.eagerReserve_isDSIC`, `eagerReserve_isIndividuallyRational`,
  `eagerReserve_isNormalized`: the eager auction is truthful, individually rational and
  normalized for nonnegative reserves.
* Threshold structure: `price_eq_of_wins` (the price a winner pays does not depend on its own
  bid), `wins_of_price_lt` (a bid above the price of a winning bid also wins),
  `reserve_le_price`, `price_le_bid`.
* `PersonalizedReserve.revenue_eq`: the seller's receipt is the winner's price, or `0` when no
  bidder clears its reserve.
* `PersonalizedReserve.anonymousReserve_revenue_ge`: profile by profile, the anonymous-reserve
  auction collects at least what the common price `r` collects (the price `r` if some value
  reaches it, else nothing). This is a revenue comparison, not an identity of mechanisms: the
  winners and payments of the two rules differ in general.

## References

* J. D. Hartline and T. Roughgarden, "Simple versus optimal mechanisms", *Proceedings of the
  10th ACM Conference on Electronic Commerce (EC 2009)*, pp. 225–234, §2 (the VCG mechanism with
  reserve prices `VCG_r`, truthful and individually rational for every reserve vector).
* P. Dhangwatnotai, T. Roughgarden and Q. Yan, "Revenue maximization with a single sample",
  *Games and Economic Behavior* 91 (2015), 318–333, §2.2 (eager and lazy reserves) and the proof
  of Corollary 3.4 (they agree for a common reserve in matroid environments); extended abstract
  in *Proceedings of the 11th ACM Conference on Electronic Commerce (EC 2010)*.
* W. Vickrey, "Counterspeculation, auctions, and competitive sealed tenders", *J. Finance* 16
  (1961), 8–37.
-/

namespace MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve

open Finset

/-! ### Facts about `vickreyWinner` and `vickreyPrice` -/

section Vickrey

variable {n : ℕ} [Nonempty (Fin n)]

/-- **Characterization of the Vickrey winner.** `vickreyWinner b = i` iff bidder `i` has a
highest bid and every lower index bids strictly less (least-index tie-break). -/
theorem vickreyWinner_eq_iff (b : Fin n → ℝ) (i : Fin n) :
    vickreyWinner b = i ↔ (∀ j, b j ≤ b i) ∧ ∀ j, j < i → b j < b i := by
  constructor
  · rintro rfl
    refine ⟨vickreyWinner_max b, fun j hj => ?_⟩
    by_contra hle
    push Not at hle
    have hjS : j ∈ Finset.univ.filter (fun k => ∀ l, b l ≤ b k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun l => (vickreyWinner_max b l).trans hle⟩
    have := Finset.min'_le _ _ hjS
    exact absurd hj (not_lt_of_ge this)
  · rintro ⟨hmax, hlt⟩
    have hiS : i ∈ Finset.univ.filter (fun k => ∀ l, b l ≤ b k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmax⟩
    have hle : vickreyWinner b ≤ i := Finset.min'_le _ _ hiS
    rcases lt_or_eq_of_le hle with h | h
    · have h1 := hlt _ h
      have h2 := vickreyWinner_max b i
      exact absurd h2 (not_le_of_gt h1)
    · exact h

/-- **A strict maximum wins.** If bidder `i` bids strictly more than every other bidder,
`i` is the Vickrey winner. -/
theorem vickreyWinner_eq_of_forall_lt {b : Fin n → ℝ} {i : Fin n}
    (h : ∀ j, j ≠ i → b j < b i) : vickreyWinner b = i := by
  rw [vickreyWinner_eq_iff]
  refine ⟨fun j => ?_, fun j hj => h j (ne_of_lt hj)⟩
  by_cases hj : j = i
  · rw [hj]
  · exact (h j hj).le

/-- Every bid other than the winner's is at most the Vickrey price. -/
theorem le_vickreyPrice (b : Fin n → ℝ) {j : Fin n} (hj : j ≠ vickreyWinner b) :
    b j ≤ vickreyPrice b := by
  have hne : ((Finset.univ.erase (vickreyWinner b)).image b).Nonempty :=
    ⟨b j, Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩⟩
  unfold vickreyPrice
  rw [dite_eq_left hne]
  exact Finset.le_max' _ _ (Finset.mem_image.mpr
    ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩)

/-- The Vickrey price is at most any nonnegative bound on the other bids. -/
theorem vickreyPrice_le_of_forall {b : Fin n → ℝ} {x : ℝ} (hx0 : 0 ≤ x)
    (hx : ∀ j, j ≠ vickreyWinner b → b j ≤ x) : vickreyPrice b ≤ x := by
  unfold vickreyPrice
  split
  · apply Finset.max'_le
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact hx j (Finset.mem_erase.mp hj).1
  · exact hx0

/-- The Vickrey price is at most the larger of the winning bid and `0`. -/
theorem vickreyPrice_le_max_winner (b : Fin n → ℝ) :
    vickreyPrice b ≤ max (b (vickreyWinner b)) 0 :=
  vickreyPrice_le_of_forall (le_max_right _ _)
    (fun j _ => (vickreyWinner_max b j).trans (le_max_left _ _))

/-- **The price ignores the winner's own bid.** Two profiles with the same winner `i` that
agree off `i` have the same Vickrey price. -/
theorem vickreyPrice_congr {b c : Fin n → ℝ} {i : Fin n} (hb : vickreyWinner b = i)
    (hc : vickreyWinner c = i) (h : ∀ j, j ≠ i → b j = c j) :
    vickreyPrice b = vickreyPrice c := by
  have himg : (Finset.univ.erase (vickreyWinner b)).image b =
      (Finset.univ.erase (vickreyWinner c)).image c := by
    rw [hb, hc]
    exact Finset.image_congr (fun j hj => h j (Finset.mem_erase.mp hj).1)
  unfold vickreyPrice
  simp only [himg]

end Vickrey

/-! ### The eager auction -/

variable {n : ℕ}

/-- **Filtered bid.** A bid that clears its bidder's reserve is kept; a bid below it is
replaced by `-1`, below every surviving bid when reserves are nonnegative. -/
noncomputable def filteredBid (r b : Fin n → ℝ) (j : Fin n) : ℝ :=
  if r j ≤ b j then b j else -1

/-- **Some bidder clears its reserve.** -/
def HasSurvivor (r b : Fin n → ℝ) : Prop :=
  ∃ j, r j ≤ b j

noncomputable instance (r b : Fin n → ℝ) : Decidable (HasSurvivor r b) := by
  unfold HasSurvivor; infer_instance

variable [Nonempty (Fin n)]

/-- **Eager winner.** The Vickrey winner of the filtered bids: the least index among the highest
bids that clear their reserves (when there is such a bid). -/
noncomputable def eagerWinner (r b : Fin n → ℝ) : Fin n :=
  vickreyWinner (filteredBid r b)

/-- **Eager price.** The larger of the winner's reserve and the Vickrey price of the filtered
bids (the highest other filtered bid, a discarded rival counting as `-1`, or `0` with no rival).
For nonnegative reserves this is the larger of the winner's reserve and the highest surviving
rival bid, and the reserve alone when no rival survives. -/
noncomputable def eagerPrice (r b : Fin n → ℝ) : ℝ :=
  max (r (eagerWinner r b)) (vickreyPrice (filteredBid r b))

/-- **Bidder `i` wins the eager auction** at the profile `b`: some bid clears its reserve and
`i` is the eager winner. -/
def Wins (r b : Fin n → ℝ) (i : Fin n) : Prop :=
  HasSurvivor r b ∧ eagerWinner r b = i

noncomputable instance (r b : Fin n → ℝ) (i : Fin n) : Decidable (Wins r b i) := by
  unfold Wins; infer_instance

/-- **The second-price auction with eager personalized reserves** (single-item `VCG_r` of
Hartline and Roughgarden 2009, §2; eager reserves of Dhangwatnotai, Roughgarden and Yan 2015,
§2.2). Bidders below their reserves are discarded first; the highest
remaining bidder (least index on ties) gets the item and pays `eagerPrice`; if every bidder is
discarded, nobody gets the item and nobody pays. Allocations are unit vectors or `0`. -/
noncomputable def eagerReserve (n : ℕ) [Nonempty (Fin n)] (r : Fin n → ℝ) :
    QuasilinearMechanism (Fin n) (insert 0 (unitVectors (Fin n))) where
  alloc b := if HasSurvivor r b then Pi.single (eagerWinner r b) 1 else 0
  pay b := if HasSurvivor r b then Pi.single (eagerWinner r b) (eagerPrice r b) else 0
  alloc_mem b _ := by
    by_cases h : HasSurvivor r b
    · rw [ite_eq_left h]; exact Or.inr ⟨_, rfl⟩
    · rw [ite_eq_right h]; exact Or.inl rfl

theorem eagerReserve_alloc (r b : Fin n → ℝ) (i : Fin n) :
    (eagerReserve n r).alloc b i = if Wins r b i then 1 else 0 := by
  change (if HasSurvivor r b then (Pi.single (eagerWinner r b) (1 : ℝ) : Fin n → ℝ) else 0) i = _
  by_cases h : HasSurvivor r b
  · by_cases hw : eagerWinner r b = i
    · rw [ite_eq_left h, ite_eq_left ⟨h, hw⟩, hw, Pi.single_eq_same]
    · rw [ite_eq_left h, ite_eq_right (fun hh => hw hh.2), Pi.single_eq_of_ne (Ne.symm hw)]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h hh.1), Pi.zero_apply]

theorem eagerReserve_pay (r b : Fin n → ℝ) (i : Fin n) :
    (eagerReserve n r).pay b i = if Wins r b i then eagerPrice r b else 0 := by
  change (if HasSurvivor r b then (Pi.single (eagerWinner r b) (eagerPrice r b) : Fin n → ℝ)
    else 0) i = _
  by_cases h : HasSurvivor r b
  · by_cases hw : eagerWinner r b = i
    · rw [ite_eq_left h, ite_eq_left ⟨h, hw⟩, hw, Pi.single_eq_same]
    · rw [ite_eq_left h, ite_eq_right (fun hh => hw hh.2), Pi.single_eq_of_ne (Ne.symm hw)]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h hh.1), Pi.zero_apply]

theorem eagerReserve_utility (r b : Fin n → ℝ) (i : Fin n) (v : ℝ) :
    (eagerReserve n r).utility i v b = if Wins r b i then v - eagerPrice r b else 0 := by
  unfold QuasilinearMechanism.utility
  rw [eagerReserve_alloc, eagerReserve_pay]
  split <;> ring

/-- **The eager winner clears its reserve.** With nonnegative reserves, if some bidder clears
its reserve then so does the eager winner. -/
theorem eagerWinner_survives {r b : Fin n → ℝ} (hr : 0 ≤ r) (h : HasSurvivor r b) :
    r (eagerWinner r b) ≤ b (eagerWinner r b) := by
  obtain ⟨j, hj⟩ := h
  have hmax := vickreyWinner_max (filteredBid r b) j
  change filteredBid r b j ≤ filteredBid r b (eagerWinner r b) at hmax
  have hcj : filteredBid r b j = b j := ite_eq_left hj
  by_contra hw
  have hcw : filteredBid r b (eagerWinner r b) = -1 := ite_eq_right hw
  rw [hcj, hcw] at hmax
  have := hr j
  have : r j ≤ b j := hj
  simp only [Pi.zero_apply] at *
  linarith

/-- A winner clears its own reserve. -/
theorem Wins.reserve_le_bid {r b : Fin n → ℝ} {i : Fin n} (hr : 0 ≤ r) (h : Wins r b i) :
    r i ≤ b i := by
  have := eagerWinner_survives hr h.1
  rwa [h.2] at this

/-- **Reserve below price.** The winner pays at least its own reserve. -/
theorem reserve_le_price {r b : Fin n → ℝ} {i : Fin n} (h : Wins r b i) :
    r i ≤ eagerPrice r b := by
  unfold eagerPrice
  rw [h.2]
  exact le_max_left _ _

/-- **Price below bid.** With nonnegative reserves, the winner pays at most its bid. -/
theorem price_le_bid {r b : Fin n → ℝ} {i : Fin n} (hr : 0 ≤ r) (h : Wins r b i) :
    eagerPrice r b ≤ b i := by
  have hri := h.reserve_le_bid hr
  have hci : filteredBid r b i = b i := ite_eq_left hri
  have hb0 : 0 ≤ b i := (hr i).trans hri
  unfold eagerPrice
  rw [h.2]
  refine max_le hri ?_
  have := vickreyPrice_le_max_winner (filteredBid r b)
  change vickreyPrice (filteredBid r b) ≤ max (filteredBid r b (eagerWinner r b)) 0 at this
  rw [h.2, hci, max_eq_left hb0] at this
  exact this

/-- Every surviving rival bid is at most the winner's price. -/
theorem bid_le_price {r b : Fin n → ℝ} {i j : Fin n} (h : Wins r b i) (hji : j ≠ i)
    (hj : r j ≤ b j) : b j ≤ eagerPrice r b := by
  have hcj : filteredBid r b j = b j := ite_eq_left hj
  have hle := le_vickreyPrice (filteredBid r b) (j := j) (by
    change j ≠ eagerWinner r b
    rw [h.2]; exact hji)
  rw [hcj] at hle
  exact hle.trans (le_max_right _ _)

omit [Nonempty (Fin n)] in
/-- Filtered bids of other bidders do not depend on bidder `i`'s bid. -/
theorem filteredBid_update_of_ne (r b : Fin n → ℝ) {i j : Fin n} (hji : j ≠ i) (z z' : ℝ) :
    filteredBid r (Function.update b i z) j = filteredBid r (Function.update b i z') j := by
  unfold filteredBid
  rw [Function.update_of_ne hji, Function.update_of_ne hji]

/-- **Price is bid-independent.** If bidder `i` wins with bid `z` and with bid `z'` against the
same rival bids, it pays the same price. -/
theorem price_eq_of_wins {r b : Fin n → ℝ} {i : Fin n} {z z' : ℝ}
    (hz : Wins r (Function.update b i z) i) (hz' : Wins r (Function.update b i z') i) :
    eagerPrice r (Function.update b i z) = eagerPrice r (Function.update b i z') := by
  unfold eagerPrice
  rw [hz.2, hz'.2]
  congr 1
  exact vickreyPrice_congr hz.2 hz'.2 (fun j hj => filteredBid_update_of_ne r b hj z z')

/-- **Threshold property.** If bidder `i` wins with some bid `z` and `v` exceeds the price it
then pays, bidder `i` also wins with bid `v`, at the same price. -/
theorem wins_of_price_lt {r b : Fin n → ℝ} {i : Fin n} {z v : ℝ}
    (hz : Wins r (Function.update b i z) i) (hv : eagerPrice r (Function.update b i z) < v) :
    Wins r (Function.update b i v) i ∧
      eagerPrice r (Function.update b i v) = eagerPrice r (Function.update b i z) := by
  have hri : r i ≤ v := (reserve_le_price hz).trans hv.le
  have hsurv : r i ≤ Function.update b i v i := by rw [Function.update_self]; exact hri
  have hwin : eagerWinner r (Function.update b i v) = i := by
    apply vickreyWinner_eq_of_forall_lt
    intro j hj
    have hci : filteredBid r (Function.update b i v) i = v := by
      unfold filteredBid; rw [ite_eq_left hsurv, Function.update_self]
    rw [hci, filteredBid_update_of_ne r b hj v z]
    have hle := le_vickreyPrice (filteredBid r (Function.update b i z)) (j := j) (by
      change j ≠ eagerWinner r (Function.update b i z)
      rw [hz.2]; exact hj)
    have hp : vickreyPrice (filteredBid r (Function.update b i z)) ≤
        eagerPrice r (Function.update b i z) := le_max_right _ _
    linarith
  have hw : Wins r (Function.update b i v) i := ⟨⟨i, hsurv⟩, hwin⟩
  exact ⟨hw, price_eq_of_wins hw hz⟩

/-- **Truthful utility is nonnegative**, at every profile of rival bids (nonnegative reserves). -/
theorem utility_update_self_nonneg {r : Fin n → ℝ} (hr : 0 ≤ r) (i : Fin n) (v : ℝ)
    (b : Fin n → ℝ) : 0 ≤ (eagerReserve n r).utility i v (Function.update b i v) := by
  rw [eagerReserve_utility]
  split
  · next h =>
    have := price_le_bid hr h
    rw [Function.update_self] at this
    linarith
  · exact le_rfl

/-- **Truthful bidding is dominant**, at every profile of rival bids and for all real values and
bids (nonnegative reserves). -/
theorem utility_update_le {r : Fin n → ℝ} (hr : 0 ≤ r) (i : Fin n) (v b' : ℝ)
    (b : Fin n → ℝ) : (eagerReserve n r).utility i v (Function.update b i b') ≤
      (eagerReserve n r).utility i v (Function.update b i v) := by
  have hIR := utility_update_self_nonneg hr i v b
  rw [eagerReserve_utility]
  split
  · next h =>
    by_cases hlt : eagerPrice r (Function.update b i b') < v
    · obtain ⟨hw, hp⟩ := wins_of_price_lt h hlt
      rw [eagerReserve_utility, ite_eq_left hw, hp]
    · push Not at hlt
      linarith
  · exact hIR

/-- **The eager auction is individually rational** for nonnegative reserves. -/
theorem eagerReserve_isIndividuallyRational {r : Fin n → ℝ} (hr : 0 ≤ r) :
    (eagerReserve n r).IsIndividuallyRational :=
  fun i v b _ _ => utility_update_self_nonneg hr i v b

/-- **The eager auction is DSIC** for nonnegative reserves: bidding one's value is a dominant
strategy against every profile of rival bids (Hartline and Roughgarden 2009, §2). -/
theorem eagerReserve_isDSIC {r : Fin n → ℝ} (hr : 0 ≤ r) : (eagerReserve n r).IsDSIC :=
  fun i v b' b _ _ _ => utility_update_le hr i v b' b

/-- **The eager auction is normalized** for nonnegative reserves: a zero bid pays nothing. -/
theorem eagerReserve_isNormalized {r : Fin n → ℝ} (hr : 0 ≤ r) :
    (eagerReserve n r).IsNormalized := by
  intro i b _
  rw [eagerReserve_pay]
  split
  · next h =>
    have h1 := price_le_bid hr h
    have h2 := reserve_le_price h
    rw [Function.update_self] at h1
    have := hr i
    simp only [Pi.zero_apply] at this
    linarith
  · rfl

/-- **Revenue of the eager auction.** The payments sum to the eager price when some bidder clears
its reserve, and to `0` otherwise. -/
theorem revenue_eq (r b : Fin n → ℝ) :
    ∑ i, (eagerReserve n r).pay b i = if HasSurvivor r b then eagerPrice r b else 0 := by
  change ∑ i, (if HasSurvivor r b then Pi.single (eagerWinner r b) (eagerPrice r b) else 0) i = _
  split
  · exact Finset.sum_pi_single' _ _ _ |>.trans (ite_eq_left (Finset.mem_univ _))
  · simp

/-! ### Lazy reserves and the anonymous reserve -/

/-- **The second-price auction with lazy personalized reserves** (single-item VCG with lazy
reserves of Dhangwatnotai, Roughgarden and Yan 2015, §2.2). The Vickrey winner of all bids gets
the item only if its bid clears its own reserve, and then pays the larger of that reserve and
the Vickrey price; otherwise nobody gets the item. -/
noncomputable def lazyReserve (n : ℕ) [Nonempty (Fin n)] (r : Fin n → ℝ) :
    QuasilinearMechanism (Fin n) (insert 0 (unitVectors (Fin n))) where
  alloc b := if r (vickreyWinner b) ≤ b (vickreyWinner b) then Pi.single (vickreyWinner b) 1
    else 0
  pay b := if r (vickreyWinner b) ≤ b (vickreyWinner b) then
    Pi.single (vickreyWinner b) (max (r (vickreyWinner b)) (vickreyPrice b)) else 0
  alloc_mem b _ := by
    by_cases h : r (vickreyWinner b) ≤ b (vickreyWinner b)
    · rw [ite_eq_left h]; exact Or.inr ⟨_, rfl⟩
    · rw [ite_eq_right h]; exact Or.inl rfl

/-- **The second-price auction with anonymous reserve `ρ`**: the eager auction with the same
reserve `ρ` for every bidder. -/
noncomputable abbrev anonymousReserve (n : ℕ) [Nonempty (Fin n)] (ρ : ℝ) :
    QuasilinearMechanism (Fin n) (insert 0 (unitVectors (Fin n))) :=
  eagerReserve n (fun _ => ρ)

/-- With a common nonnegative reserve, the eager and the Vickrey winners agree when some bid
clears it. -/
theorem eagerWinner_const {ρ : ℝ} (hρ : 0 ≤ ρ) {b : Fin n → ℝ} (h : HasSurvivor (fun _ => ρ) b) :
    eagerWinner (fun _ => ρ) b = vickreyWinner b := by
  set w := vickreyWinner b with hw
  have hwmax : ∀ j, b j ≤ b w := vickreyWinner_max b
  obtain ⟨j0, hj0⟩ := h
  have hρw : ρ ≤ b w := hj0.trans (hwmax j0)
  have hfw : filteredBid (fun _ => ρ) b w = b w := ite_eq_left hρw
  rw [eagerWinner, vickreyWinner_eq_iff]
  have hfle : ∀ j, filteredBid (fun _ => ρ) b j ≤ b w := by
    intro j
    unfold filteredBid
    split
    · exact hwmax j
    · linarith
  refine ⟨fun j => by rw [hfw]; exact hfle j, fun j hj => ?_⟩
  rw [hfw]
  have hlt := ((vickreyWinner_eq_iff b w).mp hw.symm).2 j hj
  unfold filteredBid
  split
  · exact hlt
  · linarith

/-- With a common reserve, some bid clears it iff the Vickrey winner's bid does. -/
theorem hasSurvivor_const_iff (ρ : ℝ) (b : Fin n → ℝ) :
    HasSurvivor (fun _ => ρ) b ↔ ρ ≤ b (vickreyWinner b) :=
  ⟨fun ⟨j, hj⟩ => hj.trans (vickreyWinner_max b j), fun h => ⟨_, h⟩⟩

/-- Discarding bids below a common nonnegative reserve `ρ` does not change the larger of `ρ` and
the Vickrey price, once the winner is the same. -/
theorem max_vickreyPrice_filteredBid_const {ρ : ℝ} (hρ : 0 ≤ ρ) {b : Fin n → ℝ}
    (hwin : vickreyWinner (filteredBid (fun _ => ρ) b) = vickreyWinner b) :
    max ρ (vickreyPrice (filteredBid (fun _ => ρ) b)) = max ρ (vickreyPrice b) := by
  apply le_antisymm
  · refine max_le (le_max_left _ _) (vickreyPrice_le_of_forall (hρ.trans (le_max_left _ _)) ?_)
    intro j hj
    rw [hwin] at hj
    unfold filteredBid
    split
    · exact (le_vickreyPrice b hj).trans (le_max_right _ _)
    · linarith [le_max_left ρ (vickreyPrice b)]
  · refine max_le (le_max_left _ _) (vickreyPrice_le_of_forall (hρ.trans (le_max_left _ _)) ?_)
    intro j hj
    rw [← hwin] at hj
    by_cases hjρ : ρ ≤ b j
    · have h1 := le_vickreyPrice (filteredBid (fun _ => ρ) b) hj
      have h2 : filteredBid (fun _ => ρ) b j = b j := ite_eq_left hjρ
      rw [h2] at h1
      exact h1.trans (le_max_right _ _)
    · push Not at hjρ
      linarith [le_max_left ρ (vickreyPrice (filteredBid (fun _ => ρ) b))]

/-- **Common reserve: eager and lazy allocate alike** (single-item case of Dhangwatnotai,
Roughgarden and Yan 2015, proof of Corollary 3.4). -/
theorem eagerReserve_const_alloc_eq_lazy {ρ : ℝ} (hρ : 0 ≤ ρ) (b : Fin n → ℝ) :
    (eagerReserve n (fun _ => ρ)).alloc b = (lazyReserve n (fun _ => ρ)).alloc b := by
  change (if HasSurvivor (fun _ => ρ) b then
      (Pi.single (eagerWinner (fun _ => ρ) b) (1 : ℝ) : Fin n → ℝ) else 0) =
    if ρ ≤ b (vickreyWinner b) then (Pi.single (vickreyWinner b) (1 : ℝ) : Fin n → ℝ) else 0
  by_cases h : HasSurvivor (fun _ => ρ) b
  · rw [ite_eq_left h, ite_eq_left ((hasSurvivor_const_iff ρ b).mp h), eagerWinner_const hρ h]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hasSurvivor_const_iff ρ b).mpr h'))]

/-- **Common reserve: eager and lazy charge alike** (single-item case of Dhangwatnotai,
Roughgarden and Yan 2015, proof of Corollary 3.4). -/
theorem eagerReserve_const_pay_eq_lazy {ρ : ℝ} (hρ : 0 ≤ ρ) (b : Fin n → ℝ) :
    (eagerReserve n (fun _ => ρ)).pay b = (lazyReserve n (fun _ => ρ)).pay b := by
  change (if HasSurvivor (fun _ => ρ) b then
      (Pi.single (eagerWinner (fun _ => ρ) b) (eagerPrice (fun _ => ρ) b) : Fin n → ℝ) else 0) =
    if ρ ≤ b (vickreyWinner b) then
      (Pi.single (vickreyWinner b) (max ρ (vickreyPrice b)) : Fin n → ℝ) else 0
  by_cases h : HasSurvivor (fun _ => ρ) b
  · rw [ite_eq_left h, ite_eq_left ((hasSurvivor_const_iff ρ b).mp h), eagerWinner_const hρ h]
    congr 1
    exact max_vickreyPrice_filteredBid_const hρ (eagerWinner_const hρ h)
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hasSurvivor_const_iff ρ b).mpr h'))]

/-- **The lazy auction with a common nonnegative reserve is DSIC**, being the eager one. -/
theorem lazyReserve_const_isDSIC {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (lazyReserve n (fun _ => ρ)).IsDSIC := by
  have h := eagerReserve_isDSIC (n := n) (r := fun _ => ρ) (fun _ => hρ)
  intro i v b' b hv hb' hb
  have e : ∀ c, (lazyReserve n (fun _ => ρ)).utility i v c =
      (eagerReserve n (fun _ => ρ)).utility i v c := by
    intro c
    unfold QuasilinearMechanism.utility
    rw [eagerReserve_const_alloc_eq_lazy hρ, eagerReserve_const_pay_eq_lazy hρ]
  rw [e, e]
  exact h i v b' b hv hb' hb

/-- **Eager thresholds are below lazy ones.** If bidder `i` wins both auctions at the profile
`b`, the eager price is at most the lazy price `max (r i) (vickreyPrice b)`: discarded rivals
do not raise the eager price. -/
theorem eagerPrice_le_lazyPrice {r b : Fin n → ℝ} (hr : 0 ≤ r) {i : Fin n} (h : Wins r b i)
    (hlazy : vickreyWinner b = i) : eagerPrice r b ≤ max (r i) (vickreyPrice b) := by
  unfold eagerPrice
  rw [h.2]
  refine max_le (le_max_left _ _) (vickreyPrice_le_of_forall ((hr i).trans (le_max_left _ _)) ?_)
  intro j hj
  change j ≠ eagerWinner r b at hj
  rw [h.2] at hj
  unfold filteredBid
  split
  · exact (le_vickreyPrice b (by rw [hlazy]; exact hj)).trans (le_max_right _ _)
  · have := hr i
    simp only [Pi.zero_apply] at this
    linarith [le_max_left (r i) (vickreyPrice b)]

/-- **Anonymous reserve versus anonymous price, profile by profile.** For every common price
`ρ`, the second-price auction with anonymous reserve `ρ` collects at least `ρ` whenever some bid
reaches `ρ`, i.e. at least the receipt of posting the common price `ρ`. The two rules need not
have the same winner or payments. -/
theorem anonymousReserve_revenue_ge {ρ : ℝ} (b : Fin n → ℝ) :
    (if ∃ i, ρ ≤ b i then ρ else 0) ≤ ∑ i, (anonymousReserve n ρ).pay b i := by
  rw [revenue_eq]
  change (if ∃ i, ρ ≤ b i then ρ else 0) ≤
    if HasSurvivor (fun _ => ρ) b then eagerPrice (fun _ => ρ) b else 0
  by_cases h : ∃ i, ρ ≤ b i
  · have h' : HasSurvivor (fun _ => ρ) b := h
    rw [ite_eq_left h, ite_eq_left h']
    exact reserve_le_price (i := eagerWinner (fun _ => ρ) b) ⟨h', rfl⟩
  · have h' : ¬ HasSurvivor (fun _ => ρ) b := h
    rw [ite_eq_right h, ite_eq_right h']

/-- **Eager revenue is nonnegative** when all reserves are nonnegative. -/
theorem revenue_nonneg {r : Fin n → ℝ} (hr : 0 ≤ r) (b : Fin n → ℝ) :
    0 ≤ ∑ i, (eagerReserve n r).pay b i := by
  rw [revenue_eq]
  split
  · next h => exact (hr _).trans (reserve_le_price (i := eagerWinner r b) ⟨h, rfl⟩)
  · exact le_rfl

end MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve
