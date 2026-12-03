/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.MutationTiming
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chronological time from a two-rate molecular clock

Molecular time is the fraction of the cumulative mutation burden accrued by a given age.
In a lineage with one change from a positive baseline rate to a rate at least as large,
the conversion back to age depends on both the factor and its onset. Ages run from zero
to diagnosis; molecular fractions run from zero to one.

Gerstung et al., *The evolutionary history of 2,658 cancers*, Nature 578 (2020), 122–128,
Methods, “Real-time estimation of WGD and MRCA” (https://doi.org/10.1038/s41586-019-1907-7),
estimate a rate ratio from paired samples. The inverse below is an algebraic consequence
of a specified two-rate clock, not an assertion that this estimate recovers the true factor
or determines the unknown onset.
-/

@[expose] public section

namespace MathlibExt.Biology.CancerGenomics.MutationTiming

/-- A clock with a positive baseline rate, accelerated by `factor` from age `onset` onwards. -/
structure TwoRateClock where
  /-- Positive rate before the onset. -/
  baseline : ℝ
  /-- Multiplier of the baseline rate after onset. -/
  factor : ℝ
  /-- Chronological age of the change in rate. -/
  onset : ℝ
  /-- Chronological age at diagnosis, measured from age zero. -/
  diagnosis : ℝ
  baseline_pos : 0 < baseline
  one_le_factor : 1 ≤ factor
  onset_nonneg : 0 ≤ onset
  onset_le_diagnosis : onset ≤ diagnosis
  diagnosis_pos : 0 < diagnosis

namespace TwoRateClock

/-- Cumulative burden up to age `t`: the baseline rate times the rate-weighted duration. -/
noncomputable def cumulative (c : TwoRateClock) (t : ℝ) : ℝ :=
  c.baseline * (if t ≤ c.onset then t else c.onset + c.factor * (t - c.onset))

/-- Fraction of the burden at diagnosis that has accumulated by age `t`. -/
noncomputable def molecularTime (c : TwoRateClock) (t : ℝ) : ℝ :=
  c.cumulative t / c.cumulative c.diagnosis

/-- Age corresponding to a molecular fraction `T`. The branch is selected by comparing
its rate-weighted duration, not the fraction itself, with the onset age. -/
noncomputable def chronologicalTime (c : TwoRateClock) (T : ℝ) : ℝ :=
  let τ := T * (c.onset + c.factor * (c.diagnosis - c.onset))
  if τ ≤ c.onset then τ else c.onset + (τ - c.onset) / c.factor

private abbrev span (c : TwoRateClock) : ℝ := c.onset + c.factor * (c.diagnosis - c.onset)

private theorem factor_pos (c : TwoRateClock) : 0 < c.factor :=
  lt_of_lt_of_le zero_lt_one c.one_le_factor

private theorem diagnosis_le_span (c : TwoRateClock) : c.diagnosis ≤ c.span := by
  have h := mul_nonneg (sub_nonneg.mpr c.one_le_factor) (sub_nonneg.mpr c.onset_le_diagnosis)
  change c.diagnosis ≤ c.onset + c.factor * (c.diagnosis - c.onset)
  nlinarith only [h]

private theorem span_pos (c : TwoRateClock) : 0 < c.span :=
  c.diagnosis_pos.trans_le c.diagnosis_le_span

private theorem molecularTime_eq (c : TwoRateClock) (t : ℝ) :
    c.molecularTime t = (if t ≤ c.onset then t else c.onset + c.factor * (t - c.onset)) /
      c.span := by
  have hD : c.cumulative c.diagnosis = c.baseline * c.span := by
    rcases c.onset_le_diagnosis.eq_or_lt with h | h
    · simp [cumulative, span, h]
    · simp [cumulative, span, not_le.mpr h]
  rw [molecularTime, hD, cumulative, mul_div_mul_left _ _ c.baseline_pos.ne']

/-- The inverse recovers the age from its normalized cumulative burden. -/
theorem chronologicalTime_molecularTime (c : TwoRateClock) (t : ℝ) :
    c.chronologicalTime (c.molecularTime t) = t := by
  rw [molecularTime_eq]
  unfold chronologicalTime
  change (if (_ / c.span) * c.span ≤ _ then _ else _) = t
  simp only [div_mul_cancel₀ _ c.span_pos.ne']
  by_cases ht : t ≤ c.onset
  · simp [ht]
  · have h := mul_pos c.factor_pos (sub_pos.mpr (lt_of_not_ge ht))
    have hn : ¬ c.onset + c.factor * (t - c.onset) ≤ c.onset := by linarith
    rw [ite_eq_right ht, ite_eq_right hn]
    field_simp [c.factor_pos.ne']
    ring

/-- Conversely, the recovered age has the prescribed fraction of cumulative burden. -/
theorem molecularTime_chronologicalTime (c : TwoRateClock) (T : ℝ) :
    c.molecularTime (c.chronologicalTime T) = T := by
  rw [molecularTime_eq, div_eq_iff c.span_pos.ne']
  change (if c.chronologicalTime T ≤ c.onset then _ else _) = T * c.span
  unfold chronologicalTime
  by_cases h : T * c.span ≤ c.onset
  · simp only [ite_eq_left h]
  · have hd := div_pos (sub_pos.mpr (lt_of_not_ge h)) c.factor_pos
    have ht : ¬ c.onset + (T * c.span - c.onset) / c.factor ≤ c.onset := by linarith
    simp only [ite_eq_right h, ite_eq_right ht]
    field_simp [c.factor_pos.ne']
    ring

/-- Molecular time is strictly increasing with age in the two-rate model. -/
theorem strictMono_molecularTime (c : TwoRateClock) : StrictMono c.molecularTime := by
  intro s t hst
  rw [molecularTime_eq, molecularTime_eq]
  apply (div_lt_div_iff_of_pos_right c.span_pos).mpr
  by_cases hs : s ≤ c.onset <;> by_cases ht : t ≤ c.onset
  · simpa [hs, ht] using hst
  · have h := mul_pos c.factor_pos (sub_pos.mpr (lt_of_not_ge ht))
    simp only [ite_eq_left hs, ite_eq_right ht]
    linarith
  · exact (hs (hst.le.trans ht)).elim
  · simpa only [ite_eq_right hs, ite_eq_right ht, add_lt_add_iff_left,
      mul_lt_mul_iff_right₀ c.factor_pos, sub_lt_sub_iff_right] using hst

/-- At age zero no burden has accrued, and diagnosis is molecular time one. -/
theorem molecularTime_endpoints (c : TwoRateClock) :
    c.molecularTime 0 = 0 ∧ c.molecularTime c.diagnosis = 1 := by
  constructor
  · simp [molecularTime_eq, c.onset_nonneg]
  · rcases c.onset_le_diagnosis.eq_or_lt with h | h
    · simp [molecularTime_eq, span, h, c.diagnosis_pos.ne']
    · simp only [molecularTime_eq, ite_eq_right (not_le.mpr h)]
      exact div_self c.span_pos.ne'

/-- The normalized and chronological closed intervals correspond, including both endpoints. -/
theorem molecularTime_mem_Icc_iff (c : TwoRateClock) (t : ℝ) :
    c.molecularTime t ∈ Set.Icc 0 1 ↔ t ∈ Set.Icc 0 c.diagnosis := by
  calc
    _ ↔ c.molecularTime 0 ≤ c.molecularTime t ∧ c.molecularTime t ≤ c.molecularTime c.diagnosis :=
      by simp [Set.mem_Icc, c.molecularTime_endpoints.1, c.molecularTime_endpoints.2]
    _ ↔ _ := and_congr c.strictMono_molecularTime.le_iff_le c.strictMono_molecularTime.le_iff_le

private theorem age_gap (c : TwoRateClock) (T : ℝ) :
    c.chronologicalTime T - T * c.diagnosis =
      if T * c.span ≤ c.onset then T * (c.factor - 1) * (c.diagnosis - c.onset)
      else (1 - T) * (c.factor - 1) * c.onset / c.factor := by
  by_cases h : T * c.span ≤ c.onset
  · simp only [chronologicalTime, ite_eq_left h, span]
    ring
  · simp only [chronologicalTime, ite_eq_right h, span]
    field_simp [c.factor_pos.ne']
    ring

/-- The constant-rate conversion gives a lower bound on age, not an upper bound. -/
theorem linearAge_le_chronologicalTime (c : TwoRateClock) {T : ℝ} (hT : T ∈ Set.Icc 0 1) :
    T * c.diagnosis ≤ c.chronologicalTime T := by
  apply sub_nonneg.mp
  rw [c.age_gap]
  split
  · exact mul_nonneg (mul_nonneg hT.1 (sub_nonneg.mpr c.one_le_factor))
      (sub_nonneg.mpr c.onset_le_diagnosis)
  · exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hT.2)
      (sub_nonneg.mpr c.one_le_factor)) c.onset_nonneg) c.factor_pos.le

/-- With a genuine interior acceleration, the bound is strict at every interior fraction. -/
theorem linearAge_lt_chronologicalTime (c : TwoRateClock) {T : ℝ} (hT : T ∈ Set.Ioo 0 1)
    (ha : 1 < c.factor) (hs : c.onset ∈ Set.Ioo 0 c.diagnosis) :
    T * c.diagnosis < c.chronologicalTime T := by
  apply sub_pos.mp
  rw [c.age_gap]
  split
  · exact mul_pos (mul_pos hT.1 (sub_pos.mpr ha)) (sub_pos.mpr hs.2)
  · exact div_pos (mul_pos (mul_pos (sub_pos.mpr hT.2) (sub_pos.mpr ha)) hs.1) c.factor_pos

/-- The constant-rate conversion is exact for every admissible molecular time precisely when
there is no rate change, or the change is at an endpoint of the observed age interval. -/
theorem chronologicalTime_eq_linearAge_iff (c : TwoRateClock) :
    (∀ T ∈ Set.Icc (0 : ℝ) 1, c.chronologicalTime T = T * c.diagnosis) ↔
      c.factor = 1 ∨ c.onset = 0 ∨ c.onset = c.diagnosis := by
  constructor
  · intro hall
    by_contra! h
    obtain ⟨ha, hs, hD⟩ := h
    have hlt := c.linearAge_lt_chronologicalTime (T := 1 / 2) (by constructor <;> norm_num)
      (lt_of_le_of_ne c.one_le_factor ha.symm)
      ⟨lt_of_le_of_ne c.onset_nonneg hs.symm, lt_of_le_of_ne c.onset_le_diagnosis hD⟩
    exact hlt.ne' (hall _ (by constructor <;> norm_num))
  · rintro (ha | hs | hs) T hT
    · apply sub_eq_zero.mp
      rw [c.age_gap]
      split <;> simp [ha]
    · rcases hT.1.eq_or_lt with hz | hp
      · simp [← hz, chronologicalTime, c.onset_nonneg]
      · have h := mul_pos hp c.span_pos
        have hn : ¬ T * c.span ≤ c.onset := by linarith
        apply sub_eq_zero.mp
        rw [c.age_gap, ite_eq_right hn, hs]
        simp
    · have hspan : c.span = c.diagnosis := by simp [span, hs]
      have hbefore : T * c.span ≤ c.onset := by
        rw [hs, hspan]
        exact mul_le_of_le_one_left c.diagnosis_pos.le hT.2
      apply sub_eq_zero.mp
      rw [c.age_gap, ite_eq_left hbefore, hs]
      simp

/-- Chronological time maps molecular fractions from `[0, 1]` back to the full age interval. -/
theorem chronologicalTime_mem_Icc_iff (c : TwoRateClock) (T : ℝ) :
    c.chronologicalTime T ∈ Set.Icc 0 c.diagnosis ↔ T ∈ Set.Icc 0 1 := by
  rw [← c.molecularTime_mem_Icc_iff, c.molecularTime_chronologicalTime]

/-- Molecular fractions zero and one correspond to fertilization (age zero) and diagnosis. -/
theorem chronologicalTime_endpoints (c : TwoRateClock) :
    c.chronologicalTime 0 = 0 ∧ c.chronologicalTime 1 = c.diagnosis := by
  constructor
  · simpa only [c.molecularTime_endpoints.1] using c.chronologicalTime_molecularTime 0
  · simpa only [c.molecularTime_endpoints.2] using c.chronologicalTime_molecularTime c.diagnosis

end TwoRateClock

/-- Applying the clock inverse to the timing closed form recovers the age of a gain from its
*expected* multiplicity counts evaluated at the molecular fraction. With observed counts the
same substitution is a retrospective estimate, not this identity. -/
theorem GainHistory.chronologicalTime_timing_eq (h : GainHistory) (c : TwoRateClock) (t : ℝ)
    {μ : ℝ} (hμ : μ ≠ 0) {B : ℕ} (hB : ∀ i, h.desc i ≤ B) (hB1 : 1 ≤ B)
    (ha : 0 < h.amplified) :
    let E := h.expectedCount μ (c.molecularTime t)
    c.chronologicalTime (h.finalCopies * (∑ m ∈ Finset.Ico 2 (B + 1), E m) /
      (h.amplified * ∑ m ∈ Finset.range (B + 1), (m : ℝ) * E m)) = t := by
  dsimp only
  rw [← h.timing_eq (c.molecularTime t) hμ hB hB1 ha, c.chronologicalTime_molecularTime]

/-- Retrospective ratio of the relapse-only count per unit time since diagnosis to the shared
count per unit age at diagnosis. There is no estimate with zero shared count or nonpositive
time interval. An estimate below one is not a factor of an accelerating clock. -/
noncomputable def pairedSampleAcceleration (shared relapseOnly : ℕ) (diagnosis elapsed : ℝ) :
    Option ℝ :=
  if 0 < shared ∧ 0 < diagnosis ∧ 0 < elapsed then
    some (((relapseOnly : ℝ) / shared) * (diagnosis / elapsed))
  else none

end MathlibExt.Biology.CancerGenomics.MutationTiming
