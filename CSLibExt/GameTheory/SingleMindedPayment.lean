/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.GameTheory.SingleMindedGreedy
public import MathlibExt.GameTheory.MechanismDesign.SingleMinded
public import MathlibExt.GameTheory.MechanismDesign.SingleMindedBlocker
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Critical prices of the greedy single-minded auction

Lehmann, O'Callaghan and Shoham charge each greedy winner its critical value (§10,
Definition 10.1, stated there for the density score). For the score `b / √|S|` of §7 the price
of bidder `i` with request `S` is computed from the greedy run on `order.erase i` (which erases
one occurrence of `i`, giving the greedy run without `i` when `order` is duplicate-free): take
the winners of that run whose requests meet `S` (`blockers`), take the maximum of `0` and their
scores (`blockerScore`), and multiply by `√|S|` (`losPrice`). Under `order.Nodup` and
`i ∈ order`, this file proves that `losPrice` is the critical bid of the actual mechanism for
every nonempty request and that the mechanism is truthful over nonempty requests and nonnegative
bids.

## Main results

* `mem_winners_update_iff`: when `order.Nodup` and `i ∈ order`, whatever `(S, b)` bidder `i`
  reports, it wins iff its score `b / √|S|` beats every blocker in `winners req bid (order.erase i)`
  (strictly higher score, or equal score with `Precedes order i j`). The blockers come from the
  executed removal run, not from an assumption.
* `losPrice_eq_criticalPrice`: when `order.Nodup`, `i ∈ order`, and `S` is nonempty, `losPrice`
  is the infimum of `i`'s nonnegative winning bids for `S`.
* `mem_winners_of_losPrice_lt`, `notMem_winners_of_lt_losPrice`, `losPrice_mem_winners_iff`:
  when `order.Nodup`, `i ∈ order`, and `S` is nonempty, any bid strictly above `losPrice` wins,
  any nonnegative bid strictly below `losPrice` loses, and bidding `losPrice` wins iff `i`
  precedes every blocker whose score attains `blockerScore` (the maximum of `0` and the blocker
  scores).
* `bidMonotone_losWins`, `bundleMonotone_losWins`, `losPrice_le_losPrice`: monotonicity and
  nested thresholds on nonempty subrequests when `order.Nodup` and `i ∈ order`.
* `losUtility_le_truthful`: when `order.Nodup` and `i ∈ order`, no single-minded bidder of
  nonempty true request `T` and nonnegative value `v` gains by reporting any nonempty request `S`
  and nonnegative bid `b` (LOS Theorem 9.6 applied to the greedy rule);
  `losUtility_truthful_nonneg`: truthful individual rationality (`0 ≤ losUtility ...`);
  `losPayment_le_bid`, `losPayment_nonneg`.

The price is not the score of the first overlapping request in the ranking: a higher-ranked
overlapping request may be rejected in the removal run, and then a later winner sets the price
(see the tests).
-/

namespace Cslib.GameTheory.SingleMinded

open Finset Function
open MathlibExt.GameTheory.MechanismDesign.SingleMindedBlocker
open scoped List

variable {ι G : Type*} [DecidableEq ι] [DecidableEq G]
variable (req : ι → Finset G) (bid : ι → ℝ) (order : List ι) (i : ι)

/-- `[i, j]` is a sublist of `order` (for duplicate-free `order`, bidder `i` comes before bidder
`j` in the fixed priority). -/
def Precedes (i j : ι) : Prop := [i, j] <+ order

/-- The **blockers** of request `S` for bidder `i`: the winners of the greedy run after erasing
one occurrence of `i` from `order` (`order.erase i`) whose requests meet `S`, in scan order.
When `order` is duplicate-free (`order.Nodup`), this is the greedy run without `i`. -/
noncomputable def blockers (S : Finset G) : List ι :=
  (winners req bid (order.erase i)).filter fun j => !decide (Disjoint S (req j))

/-- The **LOS critical price** of request `S` for bidder `i`: the maximum of `0` and the scores
of `blockers req bid order i S`, multiplied by `√|S|`. -/
noncomputable def losPrice (S : Finset G) : ℝ :=
  price (score req bid) (blockers req bid order i S) S.card

/-- Bidder `i` wins with report `(S, b)` against the other reports of `(req, bid)`. -/
def losWins (S : Finset G) (b : ℝ) : Prop :=
  i ∈ winners (update req i S) (update bid i b) order

/-- The payment of bidder `i`: `losPrice req bid order i (req i)` if `i ∈ winners req bid order`,
and `0` otherwise. -/
noncomputable def losPayment : ℝ := by
  classical exact if i ∈ winners req bid order then losPrice req bid order i (req i) else 0

/-- The quasilinear utility of bidder `i` of true type `(T, v)` under the reported profile
`(req, bid)`: its single-minded valuation `value T v (allocation req bid order i)` (equal to `v`
if `T ⊆ allocation req bid order i` and `0` otherwise) minus `losPayment req bid order i`. -/
noncomputable def losUtility (T : Finset G) (v : ℝ) : ℝ :=
  MathlibExt.GameTheory.MechanismDesign.SingleMinded.value T v (allocation req bid order i) -
    losPayment req bid order i

variable {req bid order i}

theorem mem_blockers {S : Finset G} {j : ι} :
    j ∈ blockers req bid order i S ↔
      j ∈ winners req bid (order.erase i) ∧ ¬Disjoint S (req j) := by
  simp [blockers]

omit [DecidableEq G] in
private theorem score_update_self (S : Finset G) (b : ℝ) :
    score (update req i S) (update bid i b) i = b / √(S.card : ℝ) := by
  simp [score]

omit [DecidableEq G] in
private theorem score_update_of_ne {S : Finset G} {b : ℝ} {j : ι} (hj : j ≠ i) :
    score (update req i S) (update bid i b) j = score req bid j := by
  simp [score, update_of_ne hj]

omit [DecidableEq ι] [DecidableEq G] in
private theorem outranks_iff {req : ι → Finset G} {bid : ι → ℝ} {a c : ι} :
    Outranks req bid a c ↔ score req bid c ≤ score req bid a :=
  rankKey_le_rankKey_iff_score req bid c a

/-- **Characterization of winning.** When `order` is duplicate-free and `i ∈ order`, against
fixed other reports bidder `i` wins with report `(S, b)` iff its score `b / √|S|` beats every
blocker of `S` in `winners req bid (order.erase i)` (strictly higher score, or equal score with
`Precedes order i j`). -/
theorem mem_winners_update_iff (hl : order.Nodup) (hi : i ∈ order) (S : Finset G) (b : ℝ) :
    i ∈ winners (update req i S) (update bid i b) order ↔
      ∀ j ∈ blockers req bid order i S,
        Beats (score req bid) (Precedes order i) (b / √(S.card : ℝ)) j := by
  set req' := update req i S with hreq'
  set bid' := update bid i b with hbid'
  set x := b / √(S.card : ℝ) with hx
  obtain ⟨A, B, hsplit, herase, -⟩ := scanOrder_erase_split req' bid' hl hi
  have hnd : (A ++ i :: B).Nodup := hsplit ▸ scanOrder_nodup req' bid' hl
  have hnd' := List.nodup_append.mp hnd
  have hiA : i ∉ A := fun h ↦ hnd'.2.2 i h i List.mem_cons_self rfl
  have hiB : i ∉ B := (List.nodup_cons.mp hnd'.2.1).1
  have hAB : ∀ a ∈ A, a ∉ B := fun a ha hb ↦
    hnd'.2.2 a ha a (List.mem_cons_of_mem i hb) rfl
  have hreqA : ∀ j ∈ A, req' j = req j := fun j hj ↦
    update_of_ne (by rintro rfl; exact hiA hj) _ _
  -- The run with `i` accepts `i` iff `S` misses the winners scanned before `i`.
  have hwin : i ∈ winners req' bid' order ↔
      ∀ w ∈ scanFrom req' ∅ A, Disjoint S (req' w) := by
    unfold winners
    rw [hsplit, mem_scanFrom_append_cons_iff req' hiA hiB, empty_union, disjoint_goods_iff]
    simp [req']
  -- The run without `i` is the run on `A ++ B`.
  have hR : winners req bid (order.erase i) =
      scanFrom req' ∅ A ++ scanFrom req' (∅ ∪ goods req' (scanFrom req' ∅ A)) B := by
    rw [← winners_erase_update req bid hl i S b]
    unfold winners
    rw [herase, scanFrom_append]
  -- Position before `i` in the scan with `i` is exactly losing the comparison to `i`.
  have hpair := scanOrder_pairwise req' bid' order
  rw [hsplit, List.pairwise_append] at hpair
  have hmemA : ∀ j ∈ order, j ≠ i →
      (j ∈ A ↔ ¬Beats (score req bid) (Precedes order i) x j) := by
    intro j hjo hji
    have hsj : score req' bid' j = score req bid j := score_update_of_ne hji
    have hsi : score req' bid' i = x := score_update_self S b
    constructor
    · intro hjA hbeat
      have hji' : Outranks req' bid' j i := hpair.2.2 j hjA i List.mem_cons_self
      rw [outranks_iff, hsj, hsi] at hji'
      rcases hbeat with hlt | ⟨heq, hpre⟩
      · exact hji'.not_gt hlt
      · have hsub : [j, i] <+ scanOrder req' bid' order := by
          rw [hsplit]
          exact (List.singleton_sublist.mpr hjA).append
            (List.singleton_sublist.mpr List.mem_cons_self)
        have hij : Outranks req' bid' i j := by
          rw [outranks_iff, hsj, hsi]
          exact heq.le
        exact hji (eq_of_pair_sublist_of_pair_sublist hl
          (pair_sublist_of_scanOrder req' bid' hl hsub hij) hpre)
    · intro hnb
      by_contra hjA
      have hjB : j ∈ B := by
        have : j ∈ A ++ i :: B := hsplit ▸ (mem_scanOrder.mpr hjo)
        simpa [hjA, hji] using this
      have hij : Outranks req' bid' i j := (List.pairwise_cons.mp hpair.2.1).1 j hjB
      rw [outranks_iff, hsj, hsi] at hij
      have hsub : [i, j] <+ scanOrder req' bid' order := by
        rw [hsplit]
        exact ((List.singleton_sublist.mpr hjB).cons_cons i).trans (List.sublist_append_right A _)
      rcases hij.lt_or_eq with hlt | heq
      · exact hnb (Or.inl hlt)
      · have hji' : Outranks req' bid' j i := by
          rw [outranks_iff, hsj, hsi]
          exact heq.ge
        exact hnb (Or.inr ⟨heq, pair_sublist_of_scanOrder req' bid' hl hsub hji'⟩)
  rw [hwin]
  constructor
  · intro h j hj
    rw [mem_blockers] at hj
    obtain ⟨hjR, hjS⟩ := hj
    have hjo : j ∈ order.erase i := mem_of_mem_winners req bid _ hjR
    have hji : j ≠ i := by rintro rfl; exact hl.not_mem_erase hjo
    by_contra hnb
    have hjA := (hmemA j ((List.erase_sublist ..).subset hjo) hji).mpr hnb
    rw [hR, List.mem_append] at hjR
    rcases hjR with hjP | hjQ
    · exact hjS (hreqA j hjA ▸ h j hjP)
    · exact hAB j hjA (mem_of_mem_scanFrom req' hjQ)
  · intro h w hw
    have hwA : w ∈ A := mem_of_mem_scanFrom req' hw
    rw [hreqA w hwA]
    by_contra hd
    have hwR : w ∈ winners req bid (order.erase i) := by
      rw [hR]
      exact List.mem_append_left _ hw
    have hwo : w ∈ order.erase i := mem_of_mem_winners req bid _ hwR
    have hwi : w ≠ i := by rintro rfl; exact hl.not_mem_erase hwo
    exact (hmemA w ((List.erase_sublist ..).subset hwo) hwi).mp hwA
      (h w (mem_blockers.mpr ⟨hwR, hd⟩))

/-! ### The critical price -/

theorem winSet_losWins (hl : order.Nodup) (hi : i ∈ order) (S : Finset G) :
    MathlibExt.GameTheory.MechanismDesign.SingleMinded.winSet (losWins req bid order i) S =
      thresholdSet (score req bid) (Precedes order i) (blockers req bid order i S) S.card := by
  ext b
  simp only [MathlibExt.GameTheory.MechanismDesign.SingleMinded.winSet, thresholdSet,
    Set.mem_ofPred_eq, losWins, mem_winners_update_iff hl hi]

/-- **The removal-run price is the critical bid.** When `order` is duplicate-free, `i ∈ order`,
and `S` is nonempty, `losPrice req bid order i S` equals the critical price (infimum of
nonnegative winning bids) of `losWins req bid order i` at `S`. -/
theorem losPrice_eq_criticalPrice (hl : order.Nodup) (hi : i ∈ order) {S : Finset G}
    (hS : S.Nonempty) :
    losPrice req bid order i S =
      MathlibExt.GameTheory.MechanismDesign.SingleMinded.criticalPrice
        (losWins req bid order i) S := by
  rw [MathlibExt.GameTheory.MechanismDesign.SingleMinded.criticalPrice,
    MathlibExt.GameTheory.MechanismDesign.CriticalBid.cutoff, winSet_losWins hl hi,
    sInf_thresholdSet hS.card_pos]
  rfl

theorem losPrice_nonneg (S : Finset G) : 0 ≤ losPrice req bid order i S := price_nonneg _ _ _

/-- When `order` is duplicate-free, `i ∈ order`, and `S` is nonempty, any bid `b` strictly above
`losPrice req bid order i S` wins. -/
theorem mem_winners_of_losPrice_lt (hl : order.Nodup) (hi : i ∈ order) {S : Finset G}
    (hS : S.Nonempty) {b : ℝ} (hb : losPrice req bid order i S < b) :
    i ∈ winners (update req i S) (update bid i b) order :=
  (mem_winners_update_iff hl hi S b).mpr (mem_thresholdSet_of_price_lt hS.card_pos hb).2

/-- When `order` is duplicate-free, `i ∈ order`, and `S` is nonempty, any nonnegative bid `b`
strictly below `losPrice req bid order i S` loses. -/
theorem notMem_winners_of_lt_losPrice (hl : order.Nodup) (hi : i ∈ order) {S : Finset G}
    (hS : S.Nonempty) {b : ℝ} (hb0 : 0 ≤ b) (hb : b < losPrice req bid order i S) :
    i ∉ winners (update req i S) (update bid i b) order := fun h ↦
  notMem_thresholdSet_of_lt_price hS.card_pos hb ⟨hb0, (mem_winners_update_iff hl hi S b).mp h⟩

/-- **Equality follows the fixed priority.** When `order` is duplicate-free, `i ∈ order`, and `S`
is nonempty, bidding exactly `losPrice req bid order i S` wins iff `i` precedes every blocker
whose score attains `blockerScore (score req bid) (blockers req bid order i S)` (the maximum of
`0` and the blocker scores). -/
theorem losPrice_mem_winners_iff (hl : order.Nodup) (hi : i ∈ order) {S : Finset G}
    (hS : S.Nonempty) :
    i ∈ winners (update req i S) (update bid i (losPrice req bid order i S)) order ↔
      ∀ j ∈ blockers req bid order i S,
        score req bid j = blockerScore (score req bid) (blockers req bid order i S) →
          Precedes order i j := by
  rw [← price_mem_thresholdSet_iff hS.card_pos, mem_winners_update_iff hl hi]
  exact ⟨fun h ↦ ⟨losPrice_nonneg S, h⟩, fun h ↦ h.2⟩

/-! ### Monotonicity -/

theorem bidMonotone_losWins (hl : order.Nodup) (hi : i ∈ order) :
    MathlibExt.GameTheory.MechanismDesign.SingleMinded.BidMonotone (losWins req bid order i) := by
  intro S b b' _ h hbb'
  rw [losWins, mem_winners_update_iff hl hi] at h ⊢
  exact fun j hj ↦ (h j hj).mono (div_le_div_of_nonneg_right hbb' (Real.sqrt_nonneg _))

theorem bundleMonotone_losWins (hl : order.Nodup) (hi : i ∈ order) :
    MathlibExt.GameTheory.MechanismDesign.SingleMinded.BundleMonotone
      (losWins req bid order i) := by
  intro S S' b hb hS' hsub h
  rw [losWins, mem_winners_update_iff hl hi] at h ⊢
  intro j hj
  rw [mem_blockers] at hj
  have hj' : j ∈ blockers req bid order i S :=
    mem_blockers.mpr ⟨hj.1, fun hd ↦ hj.2 (hd.mono_left hsub)⟩
  refine (h j hj').mono (div_le_div_of_nonneg_left hb ?_ ?_)
  · exact Real.sqrt_pos.mpr (by exact_mod_cast hS'.card_pos)
  · exact Real.sqrt_le_sqrt (by exact_mod_cast card_le_card hsub)

/-- **Nested thresholds.** When `order` is duplicate-free and `i ∈ order`, shrinking a request `S`
to a nonempty subset `S' ⊆ S` never raises its price. -/
theorem losPrice_le_losPrice (hl : order.Nodup) (hi : i ∈ order) {S S' : Finset G}
    (hS' : S'.Nonempty) (hsub : S' ⊆ S) :
    losPrice req bid order i S' ≤ losPrice req bid order i S := by
  have hS : S.Nonempty := hS'.mono hsub
  rw [losPrice_eq_criticalPrice hl hi hS', losPrice_eq_criticalPrice hl hi hS]
  refine MathlibExt.GameTheory.MechanismDesign.SingleMinded.criticalPrice_le_criticalPrice
    (bundleMonotone_losWins hl hi) hS' hsub ?_
  rw [winSet_losWins hl hi]
  exact ⟨_, mem_thresholdSet_of_price_lt hS.card_pos (lt_add_one (losPrice req bid order i S))⟩

/-! ### Payments and truthfulness -/

/-- When `order` is duplicate-free, holding the candidate request `S` fixed,
`losPrice ... i S` does not depend on bidder `i`'s reported pair `(req i, bid i)`. -/
theorem losPrice_update (hl : order.Nodup) (S' : Finset G) (b' : ℝ) (S : Finset G) :
    losPrice (update req i S') (update bid i b') order i S = losPrice req bid order i S := by
  have hne : ∀ j ∈ winners req bid (order.erase i), j ≠ i := by
    rintro j hj rfl
    exact hl.not_mem_erase (mem_of_mem_winners req bid _ hj)
  have hbl : blockers (update req i S') (update bid i b') order i S =
      blockers req bid order i S := by
    unfold blockers
    rw [winners_erase_update req bid hl i S' b']
    refine List.filter_congr fun j hj ↦ ?_
    rw [update_of_ne (hne j hj)]
  unfold losPrice price blockerScore
  rw [hbl]
  congr 2
  refine List.map_congr_left fun j hj ↦ score_update_of_ne (hne j ?_)
  exact List.mem_of_mem_filter hj

/-- When `order` is duplicate-free and `i ∈ order`, the utility of a nonempty request `S` and
nonnegative bid `b` in the greedy auction equals the utility in the critical-price mechanism of
`losWins req bid order i`, for any true type `(T, v)`. -/
theorem losUtility_update_eq (hl : order.Nodup) (hi : i ∈ order) {S : Finset G}
    (hS : S.Nonempty) {b : ℝ} (hb : 0 ≤ b) (T : Finset G) (v : ℝ) :
    losUtility (update req i S) (update bid i b) order i T v =
      MathlibExt.GameTheory.MechanismDesign.SingleMinded.utility
        (losWins req bid order i) T v S b := by
  have hmem : b ∈ MathlibExt.GameTheory.MechanismDesign.SingleMinded.winSet
      (losWins req bid order i) S ↔ i ∈ winners (update req i S) (update bid i b) order :=
    MathlibExt.GameTheory.MechanismDesign.SingleMinded.mem_winSet_iff hb
  rw [losUtility, MathlibExt.GameTheory.MechanismDesign.SingleMinded.utility,
    losPayment, losPrice_update hl, update_self]
  by_cases h : i ∈ winners (update req i S) (update bid i b) order
  · have hm := hmem.mpr h
    rw [allocation_eq_of_mem _ _ _ h, update_self,
      MathlibExt.GameTheory.MechanismDesign.SingleMinded.allocation_of_mem hm,
      MathlibExt.GameTheory.MechanismDesign.SingleMinded.payment_of_mem hm,
      ← losPrice_eq_criticalPrice hl hi hS]
    simp only [h, ↓reduceIte]
  · have hm := mt hmem.mp h
    rw [allocation_eq_empty _ _ _ h,
      MathlibExt.GameTheory.MechanismDesign.SingleMinded.allocation_of_notMem hm,
      MathlibExt.GameTheory.MechanismDesign.SingleMinded.payment_of_notMem hm]
    simp only [h, ↓reduceIte]

/-- **Truthfulness of the greedy auction with critical prices.** When `order` is duplicate-free
and `i ∈ order`, against any fixed other reports a single-minded bidder of true type `(T, v)`,
with `T` nonempty and `v ≥ 0`, does not gain by reporting any nonempty request `S` and
nonnegative bid `b` instead. -/
theorem losUtility_le_truthful (hl : order.Nodup) (hi : i ∈ order) {T S : Finset G}
    (hT : T.Nonempty) (hS : S.Nonempty) {v b : ℝ} (hv : 0 ≤ v) (hb : 0 ≤ b) :
    losUtility (update req i S) (update bid i b) order i T v ≤
      losUtility (update req i T) (update bid i v) order i T v := by
  rw [losUtility_update_eq hl hi hS hb, losUtility_update_eq hl hi hT hv]
  exact MathlibExt.GameTheory.MechanismDesign.SingleMinded.utility_le_truthful
    (bidMonotone_losWins hl hi) (bundleMonotone_losWins hl hi) hT S b

/-- **Individual rationality.** When `order` is duplicate-free and `i ∈ order`, a truthful bidder
of true type `(T, v)` with `T` nonempty and `v ≥ 0` gets nonnegative utility:
`0 ≤ losUtility (update req i T) (update bid i v) order i T v`. -/
theorem losUtility_truthful_nonneg (hl : order.Nodup) (hi : i ∈ order) {T : Finset G}
    (hT : T.Nonempty) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ losUtility (update req i T) (update bid i v) order i T v := by
  rw [losUtility_update_eq hl hi hT hv]
  exact MathlibExt.GameTheory.MechanismDesign.SingleMinded.truthful_utility_nonneg hT

/-- A loser (`i ∉ winners req bid order`) pays zero. -/
theorem losPayment_of_notMem (h : i ∉ winners req bid order) : losPayment req bid order i = 0 :=
  by simp [losPayment, h]

theorem losPayment_nonneg : 0 ≤ losPayment req bid order i := by
  unfold losPayment
  split_ifs
  · exact losPrice_nonneg _
  · exact le_rfl

/-- When `order` is duplicate-free and `i ∈ order`, a winner with a nonempty request and
nonnegative bid pays at most its bid. -/
theorem losPayment_le_bid (hl : order.Nodup) (hi : i ∈ order) (hS : (req i).Nonempty)
    (hb : 0 ≤ bid i) (h : i ∈ winners req bid order) : losPayment req bid order i ≤ bid i := by
  have h' : i ∈ winners (update req i (req i)) (update bid i (bid i)) order := by
    simpa only [update_eq_self] using h
  simp only [losPayment, h, ↓reduceIte]
  exact price_le_of_mem hS.card_pos ⟨hb, (mem_winners_update_iff hl hi _ _).mp h'⟩

end Cslib.GameTheory.SingleMinded
