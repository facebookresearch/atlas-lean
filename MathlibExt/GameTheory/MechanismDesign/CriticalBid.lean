/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.MyersonPaymentStep
public import MathlibExt.GameTheory.Mechanisms.Myerson

@[expose] public section

/-!
# Critical bids for binary service

Fix the other bids and let `W` be the set of winning reports. When `W` is an upper set it can
include or exclude its lower endpoint, and it can be empty. The critical-payment rule charges
the infimum only on a win; in particular, the infimum of the empty set is never used as an
offer. Each result states which of these hypotheses it uses: that every winning report is
nonnegative (`W ⊆ Ici 0`), that `W` is an upper set, or that some report wins.

Source: T. Roughgarden, *CS364A: Algorithmic Game Theory* (Stanford, Fall 2013),
Lecture 3, Theorem 4.3, and Lecture 4, §1.3 (critical bids).
-/

namespace MathlibExt.GameTheory.MechanismDesign.CriticalBid

open Set

/-- The infimum of winning reports at fixed other bids. It is a price only on a win. -/
noncomputable def cutoff (W : Set ℝ) : ℝ := sInf W

/-- A winning bid receives one unit, a losing bid zero. -/
noncomputable def allocation (W : Set ℝ) (b : ℝ) : ℝ := by
  classical exact if b ∈ W then 1 else 0

/-- A winner pays the critical bid, a loser pays zero. -/
noncomputable def payment (W : Set ℝ) (b : ℝ) : ℝ := by
  classical exact if b ∈ W then cutoff W else 0

/-- If every winning report is nonnegative, no winning report is below the critical bid. -/
theorem cutoff_le_of_mem {W : Set ℝ} (hn : W ⊆ Ici 0) {b : ℝ} (hb : b ∈ W) :
    cutoff W ≤ b := csInf_le ⟨0, hn⟩ hb

/-- If the winning reports form a nonempty upper set, every losing report is at most the
critical bid. -/
theorem le_cutoff_of_notMem {W : Set ℝ} (hu : IsUpperSet W) (hW : W.Nonempty)
    {b : ℝ} (hb : b ∉ W) : b ≤ cutoff W := by
  apply le_csInf hW
  intro x hx
  exact le_of_not_gt fun h ↦ hb (hu h.le hx)

/-- If every winning report is nonnegative and some report wins, the critical bid is
nonnegative. -/
theorem cutoff_nonneg {W : Set ℝ} (hn : W ⊆ Ici 0) (hW : W.Nonempty) :
    0 ≤ cutoff W := le_csInf hW hn

/-- If the winning reports form an upper set of nonnegative reports, the critical-bid rule is
truthful: for every value `v` and report `b`, reporting `v` is at least as good. This covers
either endpoint priority and a never-served bidder (`W = ∅`). -/
theorem truthful {W : Set ℝ} (hu : IsUpperSet W) (hn : W ⊆ Ici 0) (v b : ℝ) :
    v * allocation W b - payment W b ≤ v * allocation W v - payment W v := by
  classical
  by_cases hv : v ∈ W <;> by_cases hb : b ∈ W
  · simp [allocation, payment, hv, hb]
  · simpa [allocation, payment, hv, hb] using cutoff_le_of_mem hn hv
  · simpa [allocation, payment, hv, hb] using le_cutoff_of_notMem hu ⟨b, hb⟩ hv
  · simp [allocation, payment, hv, hb]

/-- If every winning report is nonnegative, a truthful bidder has nonnegative utility and a
zero bid pays zero. No upper-set hypothesis is used. -/
theorem individuallyRational_normalized {W : Set ℝ} (hn : W ⊆ Ici 0) (v : ℝ) :
    0 ≤ v * allocation W v - payment W v ∧ payment W 0 = 0 := by
  classical
  constructor
  · by_cases hv : v ∈ W
    · simpa [allocation, payment, hv] using cutoff_le_of_mem hn hv
    · simp [allocation, payment, hv]
  · by_cases hz : 0 ∈ W
    · simpa [payment, hz] using le_antisymm (cutoff_le_of_mem hn hz) (cutoff_nonneg hn ⟨0, hz⟩)
    · simp [payment, hz]

/-- If the winning reports form an upper set of nonnegative reports, then at every nonnegative
bid the critical payment equals Myerson's integral payment, even if the bid exactly at the
cutoff loses or no bid can win. -/
theorem myersonPayment_eq {W : Set ℝ} (hu : IsUpperSet W) (hn : W ⊆ Ici 0)
    {b : ℝ} (hb : 0 ≤ b) : myersonPayment (allocation W) b = payment W b := by
  classical
  by_cases hw : b ∈ W
  · have hstep : ∀ t : ℝ, t ≠ cutoff W → allocation W t = if cutoff W ≤ t then 1 else 0 := by
      intro t ht
      by_cases hx : t ∈ W
      · simp [allocation, hx, cutoff_le_of_mem hn hx]
      · have hlt : t < cutoff W := lt_of_le_of_ne (le_cutoff_of_notMem hu ⟨b, hw⟩ hx) ht
        simp [allocation, hx, not_le.mpr hlt]
    have ha := myersonPayment_eq_sum_of_step (ι := Unit) 0 (fun _ ↦ cutoff W) (fun _ ↦ 1)
      (fun _ ↦ cutoff_nonneg hn ⟨b, hw⟩) (Q := allocation W) (b := b)
    apply Eq.trans (ha ?_ ?_ hb)
    · simp [payment, hw, cutoff_le_of_mem hn hw]
    · filter_upwards [(MeasureTheory.volume.restrict (Ioc 0 b)).ae_ne (cutoff W)] with t ht
      simpa using hstep t ht
    · simp [allocation, hw, cutoff_le_of_mem hn hw]
  · have hi : (∫ t in (0 : ℝ)..b, allocation W t) = ∫ _ in (0 : ℝ)..b, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hb
      intro t ht
      have hnot : t ∉ W := fun hx ↦ hw (hu ht.2.le hx)
      simp [allocation, hnot]
    rw [myersonPayment, hi]
    simp [allocation, payment, hw]

/-- The winning bids on a bidder's nonnegative own-report axis. The other bids are fixed. -/
def winningReports {n : ℕ} (x : (Fin n → ℝ) → Fin n → Bool) (i : Fin n)
    (b : Fin n → ℝ) : Set ℝ := {z | 0 ≤ z ∧ x (Function.update b i z) i = true}

/-- The frozen own-report axis is unchanged by an update at that bidder. -/
@[simp] theorem winningReports_update {n : ℕ} (x : (Fin n → ℝ) → Fin n → Bool) (i : Fin n)
    (b : Fin n → ℝ) (z : ℝ) :
    winningReports x i (Function.update b i z) = winningReports x i b := by
  ext t
  simp [winningReports]

/-- The zero-one allocation with its critical payments is DSIC if, at every nonnegative
profile, each bidder's own-bid slice is monotone on the nonnegative bids. Neither a winning bid
nor a tie convention is required. -/
theorem dsic {n : ℕ} (x : (Fin n → ℝ) → Fin n → Bool)
    (hm : ∀ (i : Fin n) (b : Fin n → ℝ), (∀ j, 0 ≤ b j) →
      MonotoneOn (fun t ↦ x (Function.update b i t) i) (Ici 0)) :
    DSIC (fun b i ↦ if x b i then 1 else 0) (fun b i ↦ payment (winningReports x i b) (b i)) := by
  intro i v z b hv hz hb
  have hu : IsUpperSet (winningReports x i b) := by
    intro s t hst hs
    refine ⟨hs.1.trans hst, ?_⟩
    have h : x (Function.update b i s) i ≤ x (Function.update b i t) i :=
      hm i b hb hs.1 (hs.1.trans hst) hst
    rw [hs.2] at h
    exact le_antisymm (Bool.le_true _) h
  have hav (t : ℝ) (ht : 0 ≤ t) : allocation (winningReports x i b) t =
      (if x (Function.update b i t) i then 1 else 0) := by
    classical
    simp [allocation, winningReports, ht]
  simpa only [winningReports_update, Function.update_self, hav _ hv, hav _ hz] using
    truthful hu (fun _ h ↦ h.1) v z

/-- Service is monotone for an upper set of winning reports, regardless of whether its
boundary point wins. Together with `myerson_monotone`, this relates the binary threshold
and allocation-curve conventions. -/
theorem allocation_monotone {W : Set ℝ} (hu : IsUpperSet W) : Monotone (allocation W) := by
  classical
  intro s t hst
  by_cases hs : s ∈ W
  · simp [allocation, hs, hu hst hs]
  · by_cases ht : t ∈ W <;> simp [allocation, hs, ht]

/-- At a truthful nonnegative profile, each bidder covers its payment, and replacing its bid
by zero makes it pay zero. No monotonicity hypothesis is used. Outside the type domain no welfare
or feasibility assertion is made. -/
theorem profile_individuallyRational_normalized {n : ℕ} (x : (Fin n → ℝ) → Fin n → Bool)
    (b : Fin n → ℝ) (hb : ∀ j, 0 ≤ b j) (i : Fin n) :
    0 ≤ b i * (if x b i then 1 else 0) - payment (winningReports x i b) (b i) ∧
      payment (winningReports x i (Function.update b i 0)) 0 = 0 := by
  classical
  have hx : winningReports x i b ⊆ Ici 0 := fun _ h ↦ h.1
  simpa [allocation, winningReports, hb i] using individuallyRational_normalized hx (b i)

/-- At a nonnegative profile where the bidder's own-bid slice is monotone on the nonnegative
bids, the critical payment (the critical bid on a win, zero on a loss) equals Myerson's payment
for that slice. -/
theorem profile_myersonPayment_eq {n : ℕ} (x : (Fin n → ℝ) → Fin n → Bool)
    (b : Fin n → ℝ) (hb : ∀ j, 0 ≤ b j) (i : Fin n)
    (hm : MonotoneOn (fun z ↦ x (Function.update b i z) i) (Ici 0)) :
    myersonPayment (fun z ↦ if x (Function.update b i z) i then 1 else 0) (b i) =
      payment (winningReports x i b) (b i) := by
  classical
  let W := winningReports x i b
  have hn : W ⊆ Ici 0 := fun _ h ↦ h.1
  have hu : IsUpperSet W := by
    intro s t hst hs
    refine ⟨hs.1.trans hst, ?_⟩
    have h : x (Function.update b i s) i ≤ x (Function.update b i t) i :=
      hm hs.1 (hs.1.trans hst) hst
    rw [hs.2] at h
    exact le_antisymm (Bool.le_true _) h
  have halloc (t : ℝ) (ht : 0 ≤ t) : allocation W t =
      (if x (Function.update b i t) i then 1 else 0) := by simp [W, allocation, winningReports, ht]
  rw [← myersonPayment_eq hu hn (hb i)]
  unfold myersonPayment
  rw [halloc _ (hb i)]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le (hb i)
  intro z hz
  exact (halloc z hz.1.le).symm

end MathlibExt.GameTheory.MechanismDesign.CriticalBid
