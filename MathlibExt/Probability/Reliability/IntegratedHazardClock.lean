/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonPointProcess
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# An extended first wait from an integrated intensity

A uniform coordinate on `[0,1]` drives an inverse clock. The value infinity is part of the
range, not a fictitious finite time after the observation horizon. The finite product law
models independent coordinates; no homogeneous or strictly positive rate is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory.IntegratedHazardClock

/-- `survival h τ t = exp (-∫ s in τ..t, h s)`. For `τ ≤ t` and a nonnegative,
locally integrable rate on `[τ,∞)`, this is the probability of no event by `t`. For `t < τ`
it is `exp (∫ s in t..τ, h s)`, greater than one exactly when that integral is positive;
it is not a probability there. The real interval integral is zero when not integrable. -/
def survival (h : ℝ → ℝ) (τ t : ℝ) : ℝ := Real.exp (-(∫ s in τ..t, h s))

/-- `eventDensity h τ t = h t * exp (-∫ s in τ..t, h s)`. This raw expression is
defined on all real ages. For a nonnegative locally integrable hazard starting at `τ`, only
`t ≥ τ` is the support region for the finite-event density; the formula does not truncate values
below `τ`. Finite events need not carry total mass one. -/
def eventDensity (h : ℝ → ℝ) (τ t : ℝ) : ℝ := h t * survival h τ t

/-- For `u ∈ [0,1]`, let `S = {t | τ ≤ t ∧ u ≤ 1 - exp (-∫ s in τ..t, h s)}`.
The elapsed wait is `ENNReal.ofReal (sInf S - τ)` when `S` is nonempty, and `∞` otherwise.
It is zero at `u = 0` and infinite at `u = 1`, for any `h`. For a zero hazard every `u > 0`
has infinite wait. No division by the hazard or unique crossing is required. -/
def wait (h : ℝ → ℝ) (τ : ℝ) (u : unitInterval) : ℝ≥0∞ := by
  classical
  let S := {t | τ ≤ t ∧ (u : ℝ) ≤ 1 - survival h τ t}
  exact if S.Nonempty then ENNReal.ofReal (sInf S - τ) else ⊤

/-- The cumulative integral of a nonnegative locally integrable rate is nondecreasing on `[τ,∞)`. -/
private lemma cum_mono {h : ℝ → ℝ} {τ : ℝ} (hp : ∀ t ≥ τ, 0 ≤ h t)
    (hi : ∀ t ≥ τ, IntervalIntegrable h volume τ t) :
    MonotoneOn (fun t => ∫ s in τ..t, h s) (Ici τ) := by
  intro x hx y hy hxy
  have hadd := intervalIntegral.integral_interval_sub_left (hi y hy) (hi x hx)
  have hxy' := intervalIntegral.integral_nonneg (μ := volume) hxy (fun s hs => hp s (hx.trans hs.1))
  dsimp only
  linarith

private lemma continuousOn_survival {h : ℝ → ℝ} {τ : ℝ}
    (hi : ∀ t ≥ τ, IntervalIntegrable h volume τ t) : ContinuousOn (survival h τ) (Ici τ) := by
  intro x hx
  let b := x + 1
  have hxb : x < b := by dsimp [b]; linarith
  have hb := hx.trans hxb.le
  have hc := intervalIntegral.continuousOn_primitive_interval
    ((intervalIntegrable_iff' (μ := volume)).1 (hi b hb))
  rw [uIcc_of_le hb] at hc
  have hcx := (Real.continuous_exp.comp_continuousOn hc.neg) x ⟨hx, hxb.le⟩
  apply hcx.mono_of_mem_nhdsWithin
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds hxb)

/-- If `h ≥ 0` on `[τ,∞)` and is integrable on every `[τ,s]` there, then for `τ ≤ t`
and `u ∈ [0,1]`, `wait h τ u ≤ ofReal (t - τ)` iff `u ≤ 1 - exp (-∫ x in τ..t, h x)`.
The generalized inverse chooses the earliest crossing also when the cumulative intensity is flat. -/
theorem wait_le_iff {h : ℝ → ℝ} {τ t : ℝ} (hp : ∀ s ≥ τ, 0 ≤ h s)
    (hi : ∀ s ≥ τ, IntervalIntegrable h volume τ s) (ht : τ ≤ t) (u : unitInterval) :
    wait h τ u ≤ ENNReal.ofReal (t - τ) ↔ (u : ℝ) ≤ 1 - survival h τ t := by
  classical
  let S := {s | τ ≤ s ∧ (u : ℝ) ≤ 1 - survival h τ s}
  have hclosed : IsClosed S :=
    (continuousOn_const.sub (continuousOn_survival hi)).preimage_isClosed_of_isClosed
      isClosed_Ici (isClosed_Ici (a := (u : ℝ)))
  have hbd : BddBelow S := ⟨τ, fun _ hs => hs.1⟩
  change (if S.Nonempty then ENNReal.ofReal (sInf S - τ) else ⊤) ≤ _ ↔ _
  split_ifs with hne
  · have hs := hclosed.csInf_mem hne hbd
    rw [ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr ht), sub_le_sub_iff_right]
    constructor
    · intro hst
      exact hs.2.trans (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg
        (cum_mono hp hi hs.1 ht hst))) 1)
    · exact fun hu => csInf_le hbd ⟨ht, hu⟩
  · simp only [top_le_iff, ENNReal.ofReal_ne_top, false_iff]
    exact fun hu => hne ⟨t, ht, hu⟩

/-- For every real function `h` and real start `τ`, `u ↦ wait h τ u` on the unit interval is
measurable, without assumptions on `h`: increasing `u` shrinks the set of eligible ages and
can only increase the extended waiting time. -/
theorem measurable_wait (h : ℝ → ℝ) (τ : ℝ) : Measurable (wait h τ) := by
  classical
  apply Monotone.measurable
  intro u v huv
  let A (w : unitInterval) := {s | τ ≤ s ∧ (w : ℝ) ≤ 1 - survival h τ s}
  have hsub : A v ⊆ A u := fun _ hs => ⟨hs.1, (show (u : ℝ) ≤ v from huv).trans hs.2⟩
  have hb : BddBelow (A u) := ⟨τ, fun _ hs => hs.1⟩
  by_cases hv : (A v).Nonempty
  · have hu := hv.mono hsub
    change (if (A u).Nonempty then _ else ⊤) ≤ (if (A v).Nonempty then _ else ⊤)
    simp only [hu, hv, ↓reduceIte]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (csInf_le_csInf hb hv hsub) _)
  · change _ ≤ (if (A v).Nonempty then _ else ⊤)
    simp [hv]

/-- If `h ≥ 0` on `[τ,∞)` and is integrable on each `[τ,s]` there, then for `τ ≤ t`
the uniform probability of `wait h τ u > ofReal (t - τ)` is `ofReal (exp (-∫ x in τ..t, h x))`.
Here `t` is absolute time, and `t - τ` is elapsed time. -/
theorem volume_wait_gt {h : ℝ → ℝ} {τ t : ℝ} (hp : ∀ s ≥ τ, 0 ≤ h s)
    (hi : ∀ s ≥ τ, IntervalIntegrable h volume τ s) (ht : τ ≤ t) :
    volume {u | ENNReal.ofReal (t - τ) < wait h τ u} = ENNReal.ofReal (survival h τ t) := by
  have hS : survival h τ t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (intervalIntegral.integral_nonneg ht (fun s hs => hp s hs.1)))
  let q : unitInterval := ⟨1 - survival h τ t, sub_nonneg.mpr hS,
    sub_le_self _ (Real.exp_pos _).le⟩
  have he : {u | ENNReal.ofReal (t - τ) < wait h τ u} = Ioi q := by
    ext u
    change ENNReal.ofReal (t - τ) < wait h τ u ↔ 1 - survival h τ t < (u : ℝ)
    simpa only [not_le] using (wait_le_iff hp hi ht u).not
  rw [he, unitInterval.volume_Ioi]
  simp [q]

/-- For `h ≥ 0` on `[τ,∞)` integrable on each `[τ,s]` there, let `W = wait h τ u`
for `u ∈ [0,1]`. If `W ≠ ∞`, then `∫ x in τ..τ + W.toReal, h x = -log (1 - u)`.
The first crossing satisfies this equation; the claim does not require it to be unique. -/
theorem integral_at_wait {h : ℝ → ℝ} {τ : ℝ} (hp : ∀ s ≥ τ, 0 ≤ h s)
    (hi : ∀ s ≥ τ, IntervalIntegrable h volume τ s) (u : unitInterval)
    (hw : wait h τ u ≠ ⊤) :
    (∫ s in τ..τ + (wait h τ u).toReal, h s) = -Real.log (1 - (u : ℝ)) := by
  let t := τ + (wait h τ u).toReal
  have ht : τ ≤ t := le_add_of_nonneg_right ENNReal.toReal_nonneg
  have he : ENNReal.ofReal (t - τ) = wait h τ u := by simp [t, ENNReal.ofReal_toReal hw]
  have hu := (wait_le_iff hp hi ht u).1 he.ge
  have hEq : 1 - survival h τ t = (u : ℝ) := by
    apply le_antisymm _ hu
    by_contra! hlt
    have hc : ContinuousOn (fun s => 1 - survival h τ s) (Icc τ t) :=
      (continuousOn_const.sub (continuousOn_survival hi)).mono Icc_subset_Ici_self
    obtain ⟨s, hs, heq⟩ := intermediate_value_Ico ht hc
      ⟨by simpa [survival] using u.2.1, hlt⟩
    have hle := (wait_le_iff hp hi hs.1 u).2 heq.ge
    rw [← he, ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hs.1)] at hle
    linarith [hs.2]
  have hS : 1 - (u : ℝ) = survival h τ t := by linarith
  rw [hS, survival, Real.log_exp, neg_neg]

/-- If `h ≥ 0` on `[τ,∞)` and is integrable on every `[τ,s]` there, and
`exp (-∫ x in τ..t, h x)` tends to `q` as `t → +∞`, then the uniform probability of
`wait h τ u = ∞` is `ENNReal.ofReal q`. -/
theorem volume_wait_top_of_tendsto {h : ℝ → ℝ} {τ q : ℝ} (hp : ∀ s ≥ τ, 0 ≤ h s)
    (hi : ∀ s ≥ τ, IntervalIntegrable h volume τ s)
    (hq : Tendsto (survival h τ) atTop (𝓝 q)) :
    volume {u | wait h τ u = ⊤} = ENNReal.ofReal q := by
  let A (n : ℕ) := {u | (n : ℝ≥0∞) < wait h τ u}
  have hm (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_lt measurable_const (measurable_wait h τ)
  have ha : Antitone A := by
    intro n m hnm u hu
    exact lt_of_le_of_lt (show (n : ℝ≥0∞) ≤ m by exact_mod_cast hnm) hu
  have hlim := tendsto_measure_iInter_atTop (μ := volume) (fun n => (hm n).nullMeasurableSet)
    ha ⟨0, measure_ne_top _ _⟩
  have hinter : (⋂ n, A n) = {u | wait h τ u = ⊤} := by
    ext u
    simp only [mem_iInter, A, mem_ofPred_eq]
    constructor
    · contrapose!
      intro hfin
      obtain ⟨n, hn⟩ := exists_nat_ge (wait h τ u).toReal
      refine ⟨n, ?_⟩
      simpa [ENNReal.ofReal_toReal hfin] using ENNReal.ofReal_le_ofReal hn
    · intro he n
      simp [he]
  rw [hinter] at hlim
  apply tendsto_nhds_unique hlim
  have hseq : Tendsto (fun n : ℕ => τ + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have heq (n : ℕ) : volume (A n) = ENNReal.ofReal (survival h τ (τ + n)) := by
    simpa [A] using volume_wait_gt hp hi (le_add_of_nonneg_right (Nat.cast_nonneg n))
  simpa only [Function.comp_def, heq] using ENNReal.tendsto_ofReal (hq.comp hseq)

/-- `nextWait rates τ u = ⨅ e, wait (rates e) τ (u e)` is the infimum of elapsed waits.
The empty infimum is `∞`. For finitely many identically zero rates the value is `∞` almost
surely under product uniform coordinates; a zero coordinate can instead give zero wait. -/
def nextWait {E : Type*} (rates : E → ℝ → ℝ) (τ : ℝ) (u : E → unitInterval) : ℝ≥0∞ :=
  ⨅ e, wait (rates e) τ (u e)

/-- For a finite family of rates nonnegative on `[τ,∞)` and integrable on every
`[τ,s]` there, and `τ ≤ t`, independent uniform coordinates give
`P(nextWait rates τ > t - τ) = exp (-∑ e, ∫ x in τ..t, rates e x)`, including an empty family. -/
theorem volume_nextWait_gt {E : Type*} [Fintype E] {rates : E → ℝ → ℝ} {τ t : ℝ}
    (hp : ∀ e s, τ ≤ s → 0 ≤ rates e s)
    (hi : ∀ e s, τ ≤ s → IntervalIntegrable (rates e) volume τ s) (ht : τ ≤ t) :
    volume {u | ENNReal.ofReal (t - τ) < nextWait rates τ u} =
      ENNReal.ofReal (Real.exp (-(∑ e, ∫ s in τ..t, rates e s))) := by
  classical
  have he : {u | ENNReal.ofReal (t - τ) < nextWait rates τ u} =
      univ.pi (fun e => {u | ENNReal.ofReal (t - τ) < wait (rates e) τ u}) := by
    ext u
    change _ < ⨅ e, wait (rates e) τ (u e) ↔ _
    cases isEmpty_or_nonempty E with
    | inl h => simp [ENNReal.ofReal_lt_top]
    | inr h => simpa only [mem_univ_pi, mem_ofPred_eq] using
        (Finite.lt_ciInf_iff (f := fun e => wait (rates e) τ (u e))
          (a := ENNReal.ofReal (t - τ)))
  rw [he, volume_pi_pi]
  simp_rw [volume_wait_gt (hp _) (hi _) ht, survival]
  rw [← Finset.sum_neg_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
  exact fun _ _ => (Real.exp_pos _).le

/-- Lebesgue measure restricted to `(τ,T]` with density `ENNReal.ofReal (h t)`:
the mass of a measurable set `B` is the lower integral of `ofReal ∘ h` on `B ∩ (τ,T]`.
Negative values of `h` contribute zero; if `T ≤ τ` the measure is zero. -/
def epochIntensity (h : ℝ → ℝ) (τ T : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc τ T)).withDensity (fun t => ENNReal.ofReal (h t))

/-- If `h` is interval-integrable between `τ` and `T`, the measure with density
`ofReal (h t)` on `(τ,T]` is finite. No sign or ordering of these endpoints is assumed. -/
theorem isFiniteMeasure_epochIntensity {h : ℝ → ℝ} {τ T : ℝ}
    (hi : IntervalIntegrable h volume τ T) : IsFiniteMeasure (epochIntensity h τ T) := by
  apply isFiniteMeasure_withDensity
  exact hi.1.lintegral_lt_top.ne

/-- Let `h ≥ 0` on `[τ,∞)` be integrable on each `[τ,s]` there and `τ ≤ t`. For the
Poisson random measure with intensity `h(x) dx` restricted to `(τ,t]`, the probability of zero
points equals the uniform probability of `wait h τ u > t - τ`. -/
theorem poisson_zero_eq_wait_tail {h : ℝ → ℝ} {τ t : ℝ} (hp : ∀ s ≥ τ, 0 ≤ h s)
    (hi : ∀ s ≥ τ, IntervalIntegrable h volume τ s) (ht : τ ≤ t) :
    let _ := isFiniteMeasure_epochIntensity (hi t ht)
    MathlibExt.Probability.PoissonPointProcess.poissonPointProcess (epochIntensity h τ t)
        {η | η univ = 0} = volume {u | ENNReal.ofReal (t - τ) < wait h τ u} := by
  dsimp only
  let μ := epochIntensity h τ t
  let _ := isFiniteMeasure_epochIntensity (hi t ht)
  have hz := congrArg (fun ν : Measure ℝ≥0∞ => ν {0})
    (MathlibExt.Probability.PoissonPointProcess.map_apply_eq_poissonMeasure μ MeasurableSet.univ)
  rw [Measure.map_apply (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton _),
    Measure.map_apply (measurable_from_nat (f := (Nat.cast : ℕ → ℝ≥0∞)))
      (measurableSet_singleton _)] at hz
  have hzero : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} := by ext; simp
  rw [hzero, poissonMeasure_singleton] at hz
  have hm : μ univ = ENNReal.ofReal (∫ s in τ..t, h s) := by
    rw [intervalIntegral.integral_of_le ht, ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 (hi t ht))]
    · simp [μ, epochIntensity, withDensity_apply]
    · exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => hp s hs.1.le)
  have h0 := intervalIntegral.integral_nonneg (μ := volume) ht (fun s hs => hp s hs.1)
  rw [volume_wait_gt hp hi ht]
  change MathlibExt.Probability.PoissonPointProcess.poissonPointProcess μ
    ((fun η : Measure ℝ => η univ) ⁻¹' {0}) = _
  simpa [hm, survival, ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal h0] using hz

/-- Let `h ≥ 0` on `[τ,∞)` be integrable on every `[τ,s]` there. If
`∫ x in τ..t, h x → L` for finite real `L` as `t → +∞`, the uniform probability of an infinite
wait is exactly `ENNReal.ofReal (exp (-L))`, which is strictly positive. -/
theorem volume_wait_top_of_finite_intensity {h : ℝ → ℝ} {τ L : ℝ} (hp : ∀ s ≥ τ, 0 ≤ h s)
    (hi : ∀ s ≥ τ, IntervalIntegrable h volume τ s)
    (hL : Tendsto (fun t => ∫ s in τ..t, h s) atTop (𝓝 L)) :
    volume {u | wait h τ u = ⊤} = ENNReal.ofReal (Real.exp (-L)) :=
  volume_wait_top_of_tendsto hp hi (Real.continuous_exp.continuousAt.tendsto.comp hL.neg)

/-- For a finite family and `τ ≤ T`, `nextWait rates τ u ≤ ofReal (T - τ)` iff some
coordinate attains the infimum with a finite wait `W` satisfying `τ + W.toReal ≤ T`. An empty
family has no such coordinate. This order statement does not assume the rates have a sign. -/
theorem nextWait_by_iff {E : Type*} [Finite E] (rates : E → ℝ → ℝ) (τ : ℝ) {T : ℝ}
    (hT : τ ≤ T) (u : E → unitInterval) : nextWait rates τ u ≤ ENNReal.ofReal (T - τ) ↔
      ∃ e, wait (rates e) τ (u e) = nextWait rates τ u ∧
        τ + (wait (rates e) τ (u e)).toReal ≤ T ∧ wait (rates e) τ (u e) ≠ ⊤ := by
  have hb : ∀ x : ℝ≥0∞, x ≤ ENNReal.ofReal (T - τ) ↔ τ + x.toReal ≤ T ∧ x ≠ ⊤ := by
    intro x
    by_cases hx : x = ⊤
    · simp [hx]
    · rw [← ENNReal.ofReal_toReal hx, ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hT),
        ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      simp only [ENNReal.ofReal_ne_top, ne_eq, not_false_eq_true, and_true]
      constructor <;> intro h <;> linarith
  constructor
  · intro h
    cases isEmpty_or_nonempty E with
    | inl _ => simp [nextWait] at h
    | inr _ =>
      obtain ⟨e, he⟩ := (Finite.isLeast_ciInf (fun e => wait (rates e) τ (u e))).1
      exact ⟨e, he, (hb _).1 (he.le.trans h)⟩
  · rintro ⟨e, he, h⟩
    rw [← he]
    exact (hb _).2 h

/-- For a nonnegative rate on `[τ,∞)` integrable on each `[τ,s]`, if its accumulated
intensity tends to `+∞`, the uniform probability of `wait h τ u = ∞` is zero. The exceptional
endpoint `u = 1` still has infinite wait. -/
theorem volume_wait_top_of_divergent_intensity {h : ℝ → ℝ} {τ : ℝ} (hp : ∀ s ≥ τ, 0 ≤ h s)
    (hi : ∀ s ≥ τ, IntervalIntegrable h volume τ s)
    (hL : Tendsto (fun t => ∫ s in τ..t, h s) atTop atTop) :
    volume {u | wait h τ u = ⊤} = 0 := by
  simpa only [ENNReal.ofReal_zero] using volume_wait_top_of_tendsto hp hi
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hL)

end ProbabilityTheory.IntegratedHazardClock
