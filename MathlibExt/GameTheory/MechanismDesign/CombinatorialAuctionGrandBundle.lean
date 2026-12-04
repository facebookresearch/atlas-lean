/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VCG
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith

/-!
# Selling all goods together is a truthful `n`-approximation

With finitely many bidders, allocate the grand bundle of all goods to a bidder reporting the
highest value for it. With at least two bidders, sell it by a second-price auction: charge the
winner the highest competing grand-bundle bid. Losers get the empty bundle and pay nothing.

For normalized monotone valuations (`v ∅ = 0`, free disposal) on any finite set of goods, this
mechanism is

* **truthful with at least two bidders** (`grandBundle_truthful`): no bidder gains by reporting
  another normalized
  monotone valuation, whatever the others report. This is Vickrey's theorem for one item,
  `VCG.secondPrice_truthful`, applied to the grand-bundle values;
* **an `n`-approximation of the optimal welfare, deterministically**
  (`welfare_le_card_mul_grandBundleWelfare`): for `n` bidders, every allocation, feasible or not,
  has welfare at most `n` times the welfare of the mechanism's outcome, with no randomization and
  on every profile. The factor `n` cannot be improved for this mechanism (see the tests).

The approximation guarantee concerns welfare, not communication. The mechanism reads one real
number per bidder (`grandBundle_congr`); a real number is not a finite string of bits, so nothing
here bounds the communication of a mechanism with finite-precision messages.

## References

* Blumrosen and Nisan, “Combinatorial Auctions”, in *Algorithmic Game Theory* (2007), Chapter 11,
  Definitions 11.1–11.2 (p. 268); §11.2.1 (p. 271) for approximation factors; and the remark
  after Theorem 11.27 in §11.6 (p. 289) for the grand-bundle `n`-approximation.
* N. Nisan, “Introduction to mechanism design (for computer scientists)”, Chapter 9 of
  *Algorithmic Game Theory* (2007), Proposition 9.13.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

open Finset

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M]

/-- **Grand-bundle bids.** The reported value of each bidder for the bundle of all goods. -/
def grandBundleBids (v : ι → Finset M → ℝ) : ι → ℝ := fun i => v i univ

/-- **Grand-bundle allocation.** Every good goes to the bidder `w` picks from the grand-bundle
bids, and the others get the empty bundle. -/
def grandBundleAllocation (w : (ι → ℝ) → ι) (v : ι → Finset M → ℝ) : ι → Finset M :=
  fun i => if w (grandBundleBids v) = i then univ else ∅

/-- **Grand-bundle payment.** With at least two bidders, the winner pays the highest competing
grand-bundle bid and losers pay nothing. -/
noncomputable def grandBundlePayment [Nontrivial ι] (w : (ι → ℝ) → ι) (v : ι → Finset M → ℝ)
    (i : ι) : ℝ :=
  VCG.secondPricePayment w (grandBundleBids v) i

/-- **Quasi-linear utility.** With at least two bidders, bidder `i` gets its true value `v i`
for the bundle allocated on reports `b`, minus its payment. -/
noncomputable def grandBundleUtility [Nontrivial ι] (w : (ι → ℝ) → ι)
    (v b : ι → Finset M → ℝ) (i : ι) : ℝ :=
  v i (grandBundleAllocation w b i) - grandBundlePayment w b i

omit [Fintype ι] [DecidableEq ι] in
/-- **A highest-bid winner rule exists** for every finite, nonempty type of bidders. -/
theorem exists_highestBidder [Finite ι] [Nonempty ι] :
    ∃ w : (ι → ℝ) → ι, ∀ (t : ι → ℝ) (j : ι), t j ≤ t (w t) := by
  choose w hw using fun t : ι → ℝ => Finite.exists_max t
  exact ⟨w, hw⟩

omit [Fintype ι] in
/-- **Feasibility.** At most one bidder receives goods. -/
theorem grandBundleAllocation_pairwiseDisjoint (w : (ι → ℝ) → ι) (v : ι → Finset M → ℝ) :
    Set.univ.PairwiseDisjoint (grandBundleAllocation w v) := by
  intro i _ j _ hij
  simp only [Function.onFun, grandBundleAllocation]
  split_ifs with hi hj
  · exact absurd (hi.symm.trans hj) hij
  all_goals simp

/-- **The mechanism reads one number per bidder.** With at least two bidders, two report
profiles with the same grand-bundle values get the same allocation and payments. -/
theorem grandBundle_congr [Nontrivial ι] (w : (ι → ℝ) → ι) {v v' : ι → Finset M → ℝ}
    (h : ∀ i, v i univ = v' i univ) :
    grandBundleAllocation w v = grandBundleAllocation w v' ∧
      grandBundlePayment w v = grandBundlePayment w v' := by
  have : grandBundleBids v = grandBundleBids v' := funext h
  exact ⟨by unfold grandBundleAllocation; rw [this], by unfold grandBundlePayment; rw [this]⟩

omit [Fintype ι] [DecidableEq ι] [Fintype M] in
/-- **Normalized monotone valuations are nonnegative.** -/
theorem nonneg_of_monotone {v : Finset M → ℝ} (hmono : Monotone v) (hnorm : v ∅ = 0)
    (S : Finset M) : 0 ≤ v S :=
  hnorm ▸ hmono (empty_subset S)

omit [Fintype ι] in
/-- **Value of the received bundle.** Under normalization, bidder `i` gets its grand-bundle
value if it wins and `0` otherwise. -/
theorem apply_grandBundleAllocation (w : (ι → ℝ) → ι) (b : ι → Finset M → ℝ)
    {u : Finset M → ℝ} (hu : u ∅ = 0) (i : ι) :
    u (grandBundleAllocation w b i) = if w (grandBundleBids b) = i then u univ else 0 := by
  unfold grandBundleAllocation
  split_ifs <;> simp [hu]

/-- **Welfare of the mechanism.** With normalized valuations, the welfare of the outcome is the
winner's grand-bundle value. -/
theorem grandBundleWelfare_eq (w : (ι → ℝ) → ι) {v : ι → Finset M → ℝ}
    (hnorm : ∀ i, v i ∅ = 0) :
    ∑ i, v i (grandBundleAllocation w v i) = v (w (grandBundleBids v)) univ := by
  simp only [apply_grandBundleAllocation w v (hnorm _)]
  rw [sum_ite_eq]
  simp

/-- **Deterministic `n`-approximation.** If `w` picks a highest grand-bundle bid and valuations
are normalized and monotone, the welfare of every allocation `A` (in particular of every feasible
one) is at most the number of bidders times the welfare of the truthful outcome. -/
theorem welfare_le_card_mul_grandBundleWelfare {w : (ι → ℝ) → ι}
    (hw : ∀ (t : ι → ℝ) (j : ι), t j ≤ t (w t)) {v : ι → Finset M → ℝ}
    (hmono : ∀ i, Monotone (v i)) (hnorm : ∀ i, v i ∅ = 0) (A : ι → Finset M) :
    ∑ i, v i (A i) ≤ Fintype.card ι * ∑ i, v i (grandBundleAllocation w v i) := by
  rw [grandBundleWelfare_eq w hnorm]
  calc ∑ i, v i (A i) ≤ ∑ i, v i univ := sum_le_sum fun i _ => hmono i (subset_univ _)
    _ ≤ ∑ _i : ι, v (w (grandBundleBids v)) univ := sum_le_sum fun i _ => hw (grandBundleBids v) i
    _ = Fintype.card ι * v (w (grandBundleBids v)) univ := by
      rw [sum_const, card_univ, nsmul_eq_mul]

section Truthful

variable [Nontrivial ι]

omit [Fintype ι] [Nontrivial ι] in
/-- **Changing one report changes one grand-bundle bid.** -/
theorem grandBundleBids_update (v : ι → Finset M → ℝ) (i : ι) (r : Finset M → ℝ) :
    grandBundleBids (Function.update v i r) = Function.update (grandBundleBids v) i (r univ) := by
  funext j
  by_cases h : j = i
  · subst h; simp [grandBundleBids]
  · simp [grandBundleBids, Function.update_of_ne h]

/-- **Truthfulness.** With at least two bidders, if `w` picks a highest bid and every valuation
is normalized and monotone, bidder `i` cannot gain by reporting another normalized monotone
valuation `r` in place of `v i`. Derived from Vickrey's theorem
`VCG.secondPrice_truthful` on the grand-bundle bids. -/
theorem grandBundle_truthful {w : (ι → ℝ) → ι} (hw : ∀ (t : ι → ℝ) (j : ι), t j ≤ t (w t))
    {v : ι → Finset M → ℝ} (hmono : ∀ j, Monotone (v j)) (hnorm : ∀ j, v j ∅ = 0) (i : ι)
    {r : Finset M → ℝ} (hrmono : Monotone r) (hrnorm : r ∅ = 0) :
    grandBundleUtility w v (Function.update v i r) i ≤ grandBundleUtility w v v i := by
  have key := VCG.secondPrice_truthful hw (t := grandBundleBids v)
    (fun j => nonneg_of_monotone (hmono j) (hnorm j) univ) i
    (nonneg_of_monotone hrmono hrnorm univ)
  unfold grandBundleUtility grandBundlePayment
  rw [apply_grandBundleAllocation w _ (hnorm i), apply_grandBundleAllocation w _ (hnorm i),
    grandBundleBids_update]
  exact key

/-- **No positive transfers.** With at least two bidders and nonnegative grand-bundle bids,
payments are nonnegative. -/
theorem grandBundlePayment_nonneg (w : (ι → ℝ) → ι) {v : ι → Finset M → ℝ}
    (hv : ∀ j, 0 ≤ v j univ) (i : ι) : 0 ≤ grandBundlePayment w v i := by
  unfold grandBundlePayment VCG.secondPricePayment
  split_ifs
  · obtain ⟨j, hj⟩ := VCG.nonempty_others (ι := ι) i
    exact (hv j).trans (le_sup' (grandBundleBids v) hj)
  · exact le_rfl

/-- **Individual rationality.** With at least two bidders, if `w` picks a highest grand-bundle
bid, a truthful bidder with a normalized valuation gets nonnegative utility. A winner pays at
most its own bid; a loser pays nothing for the empty bundle. -/
theorem grandBundleUtility_nonneg {w : (ι → ℝ) → ι} (hw : ∀ (t : ι → ℝ) (j : ι), t j ≤ t (w t))
    {v : ι → Finset M → ℝ} (i : ι) (hnorm : v i ∅ = 0) :
    0 ≤ grandBundleUtility w v v i := by
  unfold grandBundleUtility grandBundlePayment VCG.secondPricePayment
  rw [apply_grandBundleAllocation w v hnorm]
  split_ifs with h
  · have : (univ.erase i).sup' (VCG.nonempty_others i) (grandBundleBids v) ≤ v i univ :=
      sup'_le _ _ fun j _ => h ▸ hw (grandBundleBids v) j
    linarith
  · simp

end Truthful

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
