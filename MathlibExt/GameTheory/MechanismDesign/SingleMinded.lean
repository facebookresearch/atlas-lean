/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.CriticalBid
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Single-minded bidders with a private bundle and a private value

A bidder of type `(T, v)` values a bundle at `v` if it contains the nonempty request `T`, and
at zero otherwise. On the economic domain `v ≥ 0`, enlarging the award cannot reduce its value
(free disposal). The value formula itself allows any real `v`. The bidder reports a request
`S` and a bid `b`; with the other reports fixed, `winSet wins S` consists of the nonnegative
bids `b` for which `wins S b` holds.

The mechanism awards exactly the reported request to a winner and nothing to a loser. A loser
pays zero. A winner pays the critical price of its reported request, the infimum of the
nonnegative winning bids for that request (`CriticalBid.cutoff`). Utility is always evaluated
at the true request `T`, never at the reported one.

## Main results

* `allocation_eq_self_or_eq_empty`, `payment_of_notMem`, `payment_of_mem`: exact award or
  nothing, zero losing payment, critical winning price.
* `criticalPrice_nonneg`, `criticalPrice_le_of_mem`: a winning price is nonnegative and at most
  the winning bid.
* `criticalPrice_le_criticalPrice`: if the original request can win and winning is monotone
  under shrinking, a nonempty subrequest has no higher critical price.
* `mem_winSet_of_criticalPrice_lt`, `notMem_winSet_of_lt_criticalPrice`: bidding below the cutoff
  loses. Bidding strictly above it wins if the request can win and bidding is monotone. A
  never-winning request has no finite offer; its real-valued infimum is never charged.
* `utility_le_truthful` (Lehmann, O'Callaghan and Shoham, Theorem 9.6): for exact awards,
  critical winning prices and zero losing payments, the two monotonicities suffice for truthful
  reporting of both coordinates when the true request is nonempty. `truthful_utility_nonneg`
  gives nonnegative truthful utility for that domain without either monotonicity assumption.

Truthfulness for each fixed reported request (`CriticalBid.truthful`) does not by itself give
`utility_le_truthful`: the bundle monotonicity is what makes reporting a larger request
unprofitable. The test file gives a bid-monotone rule with prices `3` for `{a}` and `1` for
`{a, b}` where enlarging the request pays.

## References

* D. Lehmann, L. I. O'Callaghan and Y. Shoham, "Truth revelation in approximately efficient
  combinatorial auctions", *J. ACM* 49(5) (2002), 577–602, §§5 and 9, Theorem 9.6.
* L. Blumrosen and N. Nisan, "Combinatorial auctions", Chapter 11 of N. Nisan, T. Roughgarden,
  É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press,
  2007, §11.2.
-/

namespace MathlibExt.GameTheory.MechanismDesign.SingleMinded

open Set

variable {α : Type*}

/-- The nonnegative winning bids for the reported request `S`, at fixed other reports. -/
def winSet (wins : Finset α → ℝ → Prop) (S : Finset α) : Set ℝ := {b | 0 ≤ b ∧ wins S b}

/-- The critical price of the request `S`: the infimum of its nonnegative winning bids. It is
charged only on a win. -/
noncomputable def criticalPrice (wins : Finset α → ℝ → Prop) (S : Finset α) : ℝ :=
  CriticalBid.cutoff (winSet wins S)

/-- A winner receives exactly its reported request, a loser nothing. -/
noncomputable def allocation (wins : Finset α → ℝ → Prop) (S : Finset α) (b : ℝ) :
    Finset α := by
  classical exact if b ∈ winSet wins S then S else ∅

/-- A winner pays the critical price of its reported request, a loser zero. -/
noncomputable def payment (wins : Finset α → ℝ → Prop) (S : Finset α) (b : ℝ) : ℝ :=
  CriticalBid.payment (winSet wins S) b

/-- The single-minded value is `v` if the award contains the true request `T`, and zero
otherwise. On the economic domain `v ≥ 0`, this valuation has free disposal. -/
noncomputable def value (T : Finset α) (v : ℝ) (A : Finset α) : ℝ := by
  classical exact if T ⊆ A then v else 0

/-- The quasilinear utility of a bidder of true type `(T, v)` that reports `(S, b)`. -/
noncomputable def utility (wins : Finset α → ℝ → Prop) (T : Finset α) (v : ℝ)
    (S : Finset α) (b : ℝ) : ℝ :=
  value T v (allocation wins S b) - payment wins S b

/-- Raising a nonnegative bid on a fixed request keeps a winner winning. -/
def BidMonotone (wins : Finset α → ℝ → Prop) : Prop :=
  ∀ ⦃S : Finset α⦄ ⦃b b' : ℝ⦄, 0 ≤ b → wins S b → b ≤ b' → wins S b'

/-- Shrinking the request to a nonempty subset, at the same nonnegative bid, keeps a winner
winning. -/
def BundleMonotone (wins : Finset α → ℝ → Prop) : Prop :=
  ∀ ⦃S S' : Finset α⦄ ⦃b : ℝ⦄, 0 ≤ b → S'.Nonempty → S' ⊆ S → wins S b → wins S' b

variable {wins : Finset α → ℝ → Prop} {S S' T : Finset α} {b v : ℝ}

theorem winSet_subset_Ici (wins : Finset α → ℝ → Prop) (S : Finset α) :
    winSet wins S ⊆ Ici 0 := fun _ hb ↦ hb.1

theorem mem_winSet_iff (hb : 0 ≤ b) : b ∈ winSet wins S ↔ wins S b :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hb, h⟩⟩

theorem isUpperSet_winSet (h : BidMonotone wins) (S : Finset α) :
    IsUpperSet (winSet wins S) :=
  fun _ _ hbb' hb ↦ ⟨hb.1.trans hbb', h hb.1 hb.2 hbb'⟩

theorem winSet_subset_winSet (h : BundleMonotone wins) (hS' : S'.Nonempty) (hsub : S' ⊆ S) :
    winSet wins S ⊆ winSet wins S' :=
  fun _ hb ↦ ⟨hb.1, h hb.1 hS' hsub hb.2⟩

theorem value_of_subset {A : Finset α} (h : T ⊆ A) : value T v A = v := by
  simp [value, h]

theorem value_of_not_subset {A : Finset α} (h : ¬T ⊆ A) : value T v A = 0 := by
  simp [value, h]

theorem allocation_of_mem (hb : b ∈ winSet wins S) : allocation wins S b = S := by
  simp [allocation, hb]

theorem allocation_of_notMem (hb : b ∉ winSet wins S) : allocation wins S b = ∅ := by
  simp [allocation, hb]

/-- Exact award or nothing. -/
theorem allocation_eq_self_or_eq_empty (wins : Finset α → ℝ → Prop) (S : Finset α) (b : ℝ) :
    allocation wins S b = S ∨ allocation wins S b = ∅ := by
  by_cases hb : b ∈ winSet wins S
  · exact Or.inl (allocation_of_mem hb)
  · exact Or.inr (allocation_of_notMem hb)

theorem payment_of_mem (hb : b ∈ winSet wins S) :
    payment wins S b = criticalPrice wins S := by
  simp [payment, CriticalBid.payment, criticalPrice, hb]

/-- A loser pays zero. -/
theorem payment_of_notMem (hb : b ∉ winSet wins S) : payment wins S b = 0 := by
  simp [payment, CriticalBid.payment, hb]

/-- A winning critical price is nonnegative. -/
theorem criticalPrice_nonneg (hW : (winSet wins S).Nonempty) : 0 ≤ criticalPrice wins S :=
  CriticalBid.cutoff_nonneg (winSet_subset_Ici wins S) hW

/-- A winning critical price is at most the winning bid. -/
theorem criticalPrice_le_of_mem (hb : b ∈ winSet wins S) : criticalPrice wins S ≤ b :=
  CriticalBid.cutoff_le_of_mem (winSet_subset_Ici wins S) hb

/-- Every payment is nonnegative. -/
theorem payment_nonneg (wins : Finset α → ℝ → Prop) (S : Finset α) (b : ℝ) :
    0 ≤ payment wins S b := by
  by_cases hb : b ∈ winSet wins S
  · rw [payment_of_mem hb]
    exact criticalPrice_nonneg ⟨b, hb⟩
  · rw [payment_of_notMem hb]

/-- **Nested thresholds.** Under bundle monotonicity, the critical price of a nonempty
subrequest is at most that of a request that can win. -/
theorem criticalPrice_le_criticalPrice (h : BundleMonotone wins) (hS' : S'.Nonempty)
    (hsub : S' ⊆ S) (hW : (winSet wins S).Nonempty) :
    criticalPrice wins S' ≤ criticalPrice wins S :=
  csInf_le_csInf ⟨0, winSet_subset_Ici wins S'⟩ hW (winSet_subset_winSet h hS' hsub)

/-- If winning is monotone in the bid and some nonnegative bid wins request `S`, every bid
strictly above the critical price of `S` wins it. -/
theorem mem_winSet_of_criticalPrice_lt (h : BidMonotone wins) (hW : (winSet wins S).Nonempty)
    (hb : criticalPrice wins S < b) : b ∈ winSet wins S := by
  by_contra hn
  exact (CriticalBid.le_cutoff_of_notMem (isUpperSet_winSet h S) hW hn).not_gt hb

/-- A bid strictly below the critical price loses. -/
theorem notMem_winSet_of_lt_criticalPrice (hb : b < criticalPrice wins S) :
    b ∉ winSet wins S :=
  fun hm ↦ (criticalPrice_le_of_mem hm).not_gt hb

/-- If the reported request `S` omits a good in the nonempty true request `T`, the award for
report `(S, b)` has true gross value zero. -/
theorem value_allocation_eq_zero (hT : T.Nonempty) (hTS : ¬T ⊆ S) :
    value T v (allocation wins S b) = 0 := by
  rcases allocation_eq_self_or_eq_empty wins S b with h | h <;> rw [h]
  · simp [value, hTS]
  · simp [value, Finset.subset_empty, hT.ne_empty]

/-- For a nonempty true request `T`, let `W` be its set of nonnegative winning bids. Truthful
utility is `v` times the indicator of `v ∈ W` minus the binary critical payment at `v`. -/
theorem utility_self_eq (hT : T.Nonempty) :
    utility wins T v T v =
      v * CriticalBid.allocation (winSet wins T) v - CriticalBid.payment (winSet wins T) v := by
  by_cases hm : v ∈ winSet wins T
  · simp [utility, allocation_of_mem hm, payment, value, CriticalBid.allocation, hm]
  · simp [utility, allocation_of_notMem hm, payment, value, CriticalBid.allocation,
      CriticalBid.payment, hm, Finset.subset_empty, hT.ne_empty]

/-- **Individual rationality.** With exact awards, critical winning prices and zero losing
payments, a truthful bidder with a nonempty true request has nonnegative utility. -/
theorem truthful_utility_nonneg (hT : T.Nonempty) :
    0 ≤ utility wins T v T v := by
  by_cases hm : v ∈ winSet wins T
  · rw [utility, allocation_of_mem hm, payment_of_mem hm]
    rw [value_of_subset (Finset.Subset.refl T)]
    linarith [criticalPrice_le_of_mem hm]
  · rw [utility, allocation_of_notMem hm, payment_of_notMem hm]
    simp [value, Finset.subset_empty, hT.ne_empty]

/-- **Lehmann, O'Callaghan and Shoham, Theorem 9.6 (sufficient direction).** At fixed other
reports, a winner receives exactly its reported request and pays its critical price; a loser
receives nothing and pays zero. If raising a nonnegative bid or shrinking a winning request
to a nonempty subset preserves a win, then a bidder with nonempty true request `T` cannot
increase its utility over reporting `(T, v)` by reporting any `(S, b)`. -/
theorem utility_le_truthful (hbid : BidMonotone wins) (hbundle : BundleMonotone wins)
    (hT : T.Nonempty) (S : Finset α) (b : ℝ) :
    utility wins T v S b ≤ utility wins T v T v := by
  have hIR := truthful_utility_nonneg (wins := wins) (v := v) hT
  by_cases hb : b ∈ winSet wins S
  · by_cases hTS : T ⊆ S
    · have hbT : b ∈ winSet wins T := winSet_subset_winSet hbundle hT hTS hb
      have hle := criticalPrice_le_criticalPrice hbundle hT hTS ⟨b, hb⟩
      have htr := CriticalBid.truthful (isUpperSet_winSet hbid T) (winSet_subset_Ici wins T) v b
      rw [← utility_self_eq hT] at htr
      simp only [CriticalBid.allocation, CriticalBid.payment, hbT, ite_true, mul_one] at htr
      rw [utility, allocation_of_mem hb, payment_of_mem hb]
      rw [value_of_subset hTS]
      have : CriticalBid.cutoff (winSet wins T) = criticalPrice wins T := rfl
      linarith
    · rw [utility, value_allocation_eq_zero hT hTS]
      linarith [payment_nonneg wins S b]
  · rw [utility, allocation_of_notMem hb, payment_of_notMem hb]
    simpa [value, Finset.subset_empty, hT.ne_empty] using hIR

end MathlibExt.GameTheory.MechanismDesign.SingleMinded
