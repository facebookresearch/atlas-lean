/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonMeasurableThreshold

/-! # Advancing a vector of frozen time-changed clocks to its next firing -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace ProbabilityTheory.ReactionFrozenStep

open PoissonProcess

-- The next operational threshold above the count already read is converted to physical time.
@[nolint docBlame] noncomputable def waitTime (w : ℝ≥0 → ℕ) (c rate : ℝ≥0) : ℝ≥0∞ :=
  if rate = 0 then ∞ else (threshold w (readAt (w, c) + 1) - (c : ℝ≥0∞)) / (rate : ℝ≥0∞)

lemma measurable_waitTime {Ω : Type*} [MeasurableSpace Ω] {w : Ω → ℝ≥0 → ℕ}
    {c rate : Ω → ℝ≥0} (hw : Measurable w) (hc : Measurable c) (hr : Measurable rate) :
    Measurable (fun ω ↦ waitTime (w ω) (c ω) (rate ω)) := by
  let k (ω : Ω) := readAt (w ω, c ω) + 1
  have hk : Measurable k := (measurable_readAt.comp (hw.prodMk hc)).add measurable_const
  have hb : Measurable (fun ω ↦ threshold (w ω) (k ω)) :=
    measurable_select_countable k (fun j ω ↦ threshold (w ω) j)
      (fun j ↦ hk (measurableSet_singleton j)) (fun j ↦ (measurable_threshold j).comp hw)
  have hc' : Measurable (fun ω ↦ (c ω : ℝ≥0∞)) := ENNReal.continuous_coe.measurable.comp hc
  have hr' : Measurable (fun ω ↦ (rate ω : ℝ≥0∞)) := ENNReal.continuous_coe.measurable.comp hr
  exact Measurable.ite (hr (measurableSet_singleton 0)) measurable_const ((hb.sub hc').div hr')

-- Next firing with a frozen rate. At operational reading $c$, a nondecreasing, right-continuous
-- counting path advances to $c+r\Delta$ in physical time $\Delta$ at rate $r$. Its count
-- increases exactly when the next firing time is at most $\Delta$. A rate of zero is represented
-- by an infinite waiting time.
--
-- Source: derived here by expressing the next event as the threshold for the next count.
theorem waitTime_le_iff {w : ℝ≥0 → ℕ} (hm : Monotone w) (hR : IsRightContinuous w)
    (c rate Δ : ℝ≥0) : waitTime w c rate ≤ (Δ : ℝ≥0∞) ↔ w c < w (c + rate * Δ) := by
  classical
  unfold waitTime
  by_cases hzero : rate = 0
  · simp [hzero]
  · rw [ite_eq_right hzero, readAt_eq_apply hR, ENNReal.div_le_iff
      (ENNReal.coe_eq_zero.not.mpr hzero) ENNReal.coe_ne_top, tsub_le_iff_right,
      mul_comm (Δ : ℝ≥0∞), add_comm _ (c : ℝ≥0∞), ← ENNReal.coe_mul, ← ENNReal.coe_add,
      threshold_le_iff hm hR]
    exact Nat.succ_le_iff

-- Include a deterministic deadline, so the chosen step length is always finite.
@[nolint docBlame] noncomputable def delay {ι : Type*} (w : ι → ℝ≥0 → ℕ)
    (c rate : ι → ℝ≥0) (deadline : ℝ≥0) : ℝ≥0 :=
  (min (deadline : ℝ≥0∞) (⨅ i, waitTime (w i) (c i) (rate i))).toNNReal

lemma measurable_delay {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    {w : Ω → ι → ℝ≥0 → ℕ} {c rate : Ω → ι → ℝ≥0} {deadline : Ω → ℝ≥0}
    (hw : Measurable w) (hc : Measurable c) (hr : Measurable rate) (hd : Measurable deadline) :
    Measurable (fun ω ↦ delay (w ω) (c ω) (rate ω) (deadline ω)) := by
  have hb : Measurable (fun ω ↦ ⨅ i, waitTime (w ω i) (c ω i) (rate ω i)) :=
    Measurable.iInf fun i ↦ measurable_waitTime ((measurable_pi_apply i).comp hw)
      ((measurable_pi_apply i).comp hc) ((measurable_pi_apply i).comp hr)
  exact ((ENNReal.continuous_coe.measurable.comp hd).min hb).ennreal_toNNReal

lemma coe_delay {ι : Type*} (w : ι → ℝ≥0 → ℕ) (c rate : ι → ℝ≥0) (deadline : ℝ≥0) :
    (delay w c rate deadline : ℝ≥0∞) = min (deadline : ℝ≥0∞) (⨅ i, waitTime (w i) (c i) (rate i)) :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))

lemma delay_le_deadline {ι : Type*} (w : ι → ℝ≥0 → ℕ) (c rate : ι → ℝ≥0) (deadline : ℝ≥0) :
    delay w c rate deadline ≤ deadline := by
  apply ENNReal.coe_le_coe.mp
  rw [coe_delay]
  exact min_le_left _ _

-- No counting changes before the minimum waiting time. For a vector of monotone, right-continuous
-- counting paths, if all rates are frozen, each count stays at its old value strictly before the
-- first waiting time or the deadline.
--
-- Source: derived here from the individual threshold characterization.
theorem count_eq_before_delay {ι : Type*} (w : ι → ℝ≥0 → ℕ)
    (hm : ∀ i, Monotone (w i)) (hR : ∀ i, IsRightContinuous (w i))
    (c rate : ι → ℝ≥0) (deadline Δ : ℝ≥0) (hΔ : Δ < delay w c rate deadline) (i : ι) :
    w i (c i + rate i * Δ) = w i (c i) := by
  have hd : (delay w c rate deadline : ℝ≥0∞) ≤ waitTime (w i) (c i) (rate i) := by
    rw [coe_delay]
    exact (min_le_right _ _).trans (iInf_le _ _)
  have hlt := (ENNReal.coe_lt_coe.mpr hΔ).trans_le hd
  have hle : w i (c i + rate i * Δ) ≤ w i (c i) := by
    apply le_of_not_gt
    exact fun hh ↦ hlt.not_ge ((waitTime_le_iff (hm i) (hR i) _ _ _).mpr hh)
  exact le_antisymm hle (hm i (le_add_of_nonneg_right zero_le))

private lemma exists_min_wait {ι : Type*} [Finite ι] [Nonempty ι] (f : ι → ℝ≥0∞) :
    ∃ i, (⨅ j, f j) = f i := by
  let _ := Fintype.ofFinite ι
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨i, le_antisymm (iInf_le _ _) (le_iInf fun j ↦ hi j (Finset.mem_univ _))⟩

lemma waitTime_pos {w : ℝ≥0 → ℕ} (hm : Monotone w) (hr : IsRightContinuous w)
    (c rate : ℝ≥0) : 0 < waitTime w c rate := by
  apply lt_of_not_ge
  intro h
  have h' : waitTime w c rate ≤ ((0 : ℝ≥0) : ℝ≥0∞) := by simpa only [ENNReal.coe_zero] using h
  have he := (waitTime_le_iff hm hr c rate 0).mp h'
  simp only [mul_zero, add_zero, lt_self_iff_false] at he

lemma delay_pos {ι : Type*} [Finite ι] (w : ι → ℝ≥0 → ℕ)
    (hm : ∀ i, Monotone (w i)) (hR : ∀ i, IsRightContinuous (w i))
    (c rate : ι → ℝ≥0) {deadline : ℝ≥0} (hdeadline : 0 < deadline) :
    0 < delay w c rate deadline := by
  apply ENNReal.coe_pos.mp
  rw [coe_delay]
  refine lt_min (ENNReal.coe_pos.mpr hdeadline) ?_
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    obtain ⟨i, hi⟩ := exists_min_wait (fun i ↦ waitTime (w i) (c i) (rate i))
    rw [hi]
    exact waitTime_pos (hm i) (hR i) _ _

lemma exists_count_rises_at_delay {ι : Type*} [Finite ι] (w : ι → ℝ≥0 → ℕ)
    (hm : ∀ i, Monotone (w i)) (hR : ∀ i, IsRightContinuous (w i))
    (c rate : ι → ℝ≥0) (deadline : ℝ≥0) (h : delay w c rate deadline < deadline) :
    ∃ i, w i (c i) < w i (c i + rate i * delay w c rate deadline) := by
  have hcoe := coe_delay w c rate deadline
  have hi : (⨅ i, waitTime (w i) (c i) (rate i)) < (deadline : ℝ≥0∞) := by
    by_contra! hge
    rw [min_eq_left hge] at hcoe
    exact h.not_ge (ENNReal.coe_le_coe.mp hcoe.ge)
  cases isEmpty_or_nonempty ι with
  | inl h => simp at hi
  | inr hne =>
    obtain ⟨i, hmin⟩ := exists_min_wait (fun i ↦ waitTime (w i) (c i) (rate i))
    refine ⟨i, (waitTime_le_iff (hm i) (hR i) _ _ _).mp ?_⟩
    rw [hcoe, min_eq_right hi.le, hmin]

end ProbabilityTheory.ReactionFrozenStep
