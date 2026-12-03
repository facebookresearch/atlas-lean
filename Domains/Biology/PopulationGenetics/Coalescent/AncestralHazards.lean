/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonPointProcess
public import MathlibExt.Probability.Reliability.HazardRate
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First events of the time-inhomogeneous structured coalescent

Time is age, increasing from the present into the past. The size `ν` is scaled by generation
length and has units of time. The forward parameter `m i j` is a fraction **of the source** `i`
per unit time, not a fraction of arrivals in `j`. The flow divided by the recipient's size is
therefore the rate of a backward change of lineage label, in inverse time units. The lineage
counts are fixed only until the first event or a boundary of the current species interval.

## Reference

J. Heled, D. Bryant and A. J. Drummond, *Simulating gene trees under the multispecies coalescent
and time-dependent migration*, BMC Evolutionary Biology 13 (2013), 44, Eqs. (1)–(5) and
“Migration under a species tree”. <https://doi.org/10.1186/1471-2148-13-44>
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace Biology.Coalescent.AncestralHazards

/-- A backward event channel is a coalescence in one population or an ordered move between
**distinct** populations. Empty and singleton populations may have inactive channels. -/
abbrev Channel (ι : Type*) := Sum ι {p : ι × ι // p.1 ≠ p.2}

/-- Per-lineage backward rate from `i` to `j`, from the *opposite* forward emigration fraction.
Population sizes must be positive for the rate interpretation. -/
def backwardRate {ι : Type*} (ν : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) (i j : ι) (t : ℝ) : ℝ :=
  m j i t * ν j t / ν i t

/-- Instantaneous intensity of an event channel at age `t` before the next change of counts.
Each unordered pair can coalesce, whereas each lineage can change its label independently. -/
def eventRate {ι : Type*} (ν : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) (l : ι → ℕ) :
    Channel ι → ℝ → ℝ
  | .inl i, t => (l i).choose 2 / ν i t
  | .inr ⟨(i, j), _⟩, t => l i * backwardRate ν m i j t

/-- The count-weighted rates are measurable for measurable histories. -/
theorem measurable_eventRate {ι : Type*} {ν : ι → ℝ → ℝ} {m : ι → ι → ℝ → ℝ}
    (hν : ∀ i, Measurable (ν i)) (hm : ∀ i j, Measurable (m i j)) (l : ι → ℕ)
    (e : Channel ι) : Measurable (eventRate ν m l e) := by
  rcases e with i | ⟨⟨i, j⟩, _⟩
  · exact measurable_const.div (hν i)
  · exact measurable_const.mul (((hm j i).mul (hν j)).div (hν i))

/-- Nonnegative emigration fractions and positive sizes give nonnegative channel intensities. -/
theorem eventRate_nonneg {ι : Type*} {ν : ι → ℝ → ℝ} {m : ι → ι → ℝ → ℝ} {t : ℝ}
    (hν : ∀ i, 0 < ν i t) (hm : ∀ i j, 0 ≤ m i j t) (l : ι → ℕ) (e : Channel ι) :
    0 ≤ eventRate ν m l e t := by
  rcases e with i | ⟨⟨i, j⟩, _⟩
  · exact div_nonneg (Nat.cast_nonneg _) (hν i).le
  · exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (hm j i) (hν j).le) (hν i).le)

/-- With `d` current populations there are `d` coalescence and `d(d-1)` directed move
channels before discarding inactive clocks. -/
theorem card_channel (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Fintype.card (Channel ι) = Fintype.card ι + Fintype.card ι * (Fintype.card ι - 1) := by
  let e : {p : ι × ι // p.1 ≠ p.2} ≃ (i : ι) × {j : ι // j ≠ i} :=
    { toFun := fun p => ⟨p.1.1, p.1.2, Ne.symm p.2⟩
      invFun := fun p => ⟨(p.1, p.2.1), Ne.symm p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp [Channel, Fintype.card_congr e, Fintype.card_sigma]

/-- No-event probability up to absolute age `t`, from age `τ`, for a nonnegative locally
integrable intensity `h` and `τ ≤ t`. -/
def survival (h : ℝ → ℝ) (τ t : ℝ) : ℝ := Real.exp (-(∫ s in τ..t, h s))

/-- The finite-time density, in absolute age. Its integral need not exhaust the law. -/
def eventDensity (h : ℝ → ℝ) (τ t : ℝ) : ℝ := h t * survival h τ t

/-- The extended waiting time on the uniform unit interval. Use the earliest age where the CDF
reaches `u`, subtract the current age, and return infinity if no finite age reaches it. -/
def wait (h : ℝ → ℝ) (τ : ℝ) (u : unitInterval) : ℝ≥0∞ := by
  classical
  let S := {t | τ ≤ t ∧ (u : ℝ) ≤ 1 - survival h τ t}
  exact if S.Nonempty then ENNReal.ofReal (sInf S - τ) else ⊤

/-- Cumulative intensity increases with age on the current lineage epoch. -/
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

/-- The generalized inverse works also across zero-rate plateaus. By age `t`, the clock
has rung exactly when the uniform variate is at most the finite-time CDF. -/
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

/-- The waiting time is a measurable extended random variable, including its no-event value. -/
theorem measurable_wait {h : ℝ → ℝ} {τ : ℝ} (hp : ∀ s ≥ τ, 0 ≤ h s)
    (hi : ∀ s ≥ τ, IntervalIntegrable h volume τ s) : Measurable (wait h τ) := by
  apply Monotone.measurable
  intro u v huv
  by_cases hv : wait h τ v = ⊤
  · simp [hv]
  let t := τ + (wait h τ v).toReal
  have ht : τ ≤ t := le_add_of_nonneg_right ENNReal.toReal_nonneg
  have he : ENNReal.ofReal (t - τ) = wait h τ v := by simp [t, ENNReal.ofReal_toReal hv]
  have hiff := fun a => wait_le_iff hp hi ht a
  rw [← he]
  exact (hiff u).2 ((show (u : ℝ) ≤ v from huv).trans ((hiff v).1 he.ge))

/-- The probability that the wait exceeds `t - τ`, under the uniform law. This uses absolute
ages inside the integral even when the initial age is nonzero. -/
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

/-- Integrating the finite-event density gives the probability of a finite event by the
horizon; no normalization on an infinite horizon is assumed. -/
theorem integral_eventDensity {h : ℝ → ℝ} {τ t : ℝ} (hp : ∀ s ≥ τ, 0 ≤ h s)
    (hi : ∀ s ≥ τ, IntervalIntegrable h volume τ s) (ht : τ ≤ t) :
    (∫ s in τ..t, eventDensity h τ s) = 1 - survival h τ t := by
  obtain ⟨T, hT, hd⟩ := exists_measurable_hazard ht (fun s hs => hp s hs.1) (hi t ht)
  let _ := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have law := measureReal_lt_eq_exp_of_hazard hT ht (hi t ht) hd
  have he := hd t ⟨ht, le_rfl⟩
  have hs := law t ⟨ht, le_rfl⟩
  have hcomp : {x | T x ≤ t} = {x | t < T x}ᶜ := by ext; simp
  rw [hcomp, probReal_compl_eq_one_sub (measurableSet_lt measurable_const hT), hs] at he
  refine (intervalIntegral.integral_congr fun s hs => ?_).trans he.symm
  rw [uIcc_of_le ht] at hs
  exact congrArg (h s * ·) (law s hs).symm

/-- At a finite draw, the integrated intensity equals `-log (1-u)`. Taking the earliest
crossing rather than asserting uniqueness allows the rate to vanish on an interval. -/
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

/-- The mass at infinity is the limit of the finite-horizon tails. This single statement
includes finite total intensity (`exp (-H∞)` survives) and divergent intensity (mass zero). -/
theorem volume_wait_top_of_tendsto {h : ℝ → ℝ} {τ q : ℝ} (hp : ∀ s ≥ τ, 0 ≤ h s)
    (hi : ∀ s ≥ τ, IntervalIntegrable h volume τ s)
    (hq : Tendsto (survival h τ) atTop (𝓝 q)) :
    volume {u | wait h τ u = ⊤} = ENNReal.ofReal q := by
  let A (n : ℕ) := {u | (n : ℝ≥0∞) < wait h τ u}
  have hm (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_lt measurable_const (measurable_wait hp hi)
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

/-- With independent uniform coordinates for the event channels, the next wait is the minimum
of their extended waits. The empty family and a family of inactive clocks have infimum infinity
(the latter almost surely). -/
def nextWait {E : Type*} (rates : E → ℝ → ℝ) (τ : ℝ) (u : E → unitInterval) : ℝ≥0∞ :=
  ⨅ e, wait (rates e) τ (u e)

/-- The finite-channel race survives precisely when every clock survives. The product law gives
an exponential whose exponent is minus the sum of the cumulative channel intensities. -/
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

/-- The intensity measure for a single channel on one bounded interval of absolute ages. -/
def epochIntensity (h : ℝ → ℝ) (τ T : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc τ T)).withDensity (fun t => ENNReal.ofReal (h t))

/-- Local integrability gives finite intensity on every bounded epoch. -/
theorem finite_epochIntensity {h : ℝ → ℝ} {τ T : ℝ} (hT : τ ≤ T)
    (hi : IntervalIntegrable h volume τ T) : IsFiniteMeasure (epochIntensity h τ T) := by
  apply isFiniteMeasure_withDensity
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hi).lintegral_lt_top.ne

/-- The joint point-process law on a fixed epoch: one independent inhomogeneous Poisson
counting measure per channel, with its count-weighted intensity. Counts are held fixed only
up to the first event; the construction is not a law of the entire genealogy. -/
def epochLaw {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : ι → ℝ → ℝ)
    (m : ι → ι → ℝ → ℝ) (l : ι → ℕ) (τ T : ℝ) (hT : τ ≤ T)
    (hi : ∀ e, IntervalIntegrable (eventRate ν m l e) volume τ T) :
    Measure (Channel ι → Measure ℝ) := by
  let _ e := finite_epochIntensity hT (hi e)
  exact Measure.pi fun e => MathlibExt.Probability.PoissonPointProcess.poissonPointProcess
    (epochIntensity (eventRate ν m l e) τ T)

/-- On a bounded epoch, zero points in a single channel have exactly the same probability
as the uniform-inversion clock not ringing before the end. -/
theorem poisson_zero_eq_wait_tail {h : ℝ → ℝ} {τ t : ℝ} (hp : ∀ s ≥ τ, 0 ≤ h s)
    (hi : ∀ s ≥ τ, IntervalIntegrable h volume τ s) (ht : τ ≤ t) :
    let _ := finite_epochIntensity ht (hi t ht)
    MathlibExt.Probability.PoissonPointProcess.poissonPointProcess (epochIntensity h τ t)
        {η | η univ = 0} = volume {u | ENNReal.ofReal (t - τ) < wait h τ u} := by
  dsimp only
  let μ := epochIntensity h τ t
  let _ := finite_epochIntensity ht (hi t ht)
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

/-- At a split, distribute the parent label's incoming flow in proportion to the two daughter
sizes. The two contributions sum to the unsplit flow, and dividing each by the daughter size
recovers the same per-lineage backward hazard. -/
theorem split_flow {F n₁ n₂ : ℝ} (h₁ : 0 < n₁) (h₂ : 0 < n₂) :
    let F₁ := F * n₁ / (n₁ + n₂)
    let F₂ := F * n₂ / (n₁ + n₂)
    F₁ + F₂ = F ∧ F₁ / n₁ = F / (n₁ + n₂) ∧ F₂ / n₂ = F / (n₁ + n₂) := by
  dsimp only
  have hs := (add_pos h₁ h₂).ne'
  constructor
  · field_simp
  constructor <;> field_simp

/-- On an affine segment with nonconstant denominator the backward rate separates into affine
and reciprocal terms (Eq. 5); the same three coefficients work throughout the segment. -/
theorem backwardRate_affine {ι : Type*} {ν : ι → ℝ → ℝ} {m : ι → ι → ℝ → ℝ}
    (i j : ι) (a b c d p q : ℝ) (hq : q ≠ 0) :
    ∃ A B C : ℝ, ∀ t, m j i t = a + b * t → ν j t = c + d * t → ν i t = p + q * t →
      ν i t ≠ 0 → backwardRate ν m i j t = A + B * t + C / (p + q * t) := by
  let B := b * d / q
  let A := (a * d + b * c - p * B) / q
  refine ⟨A, B, a * c - p * A, ?_⟩
  intro t hm hj hi hn
  rw [hi] at hn
  rw [backwardRate, hm, hj, hi, div_eq_iff hn, add_mul (A + B * t), div_mul_cancel₀ _ hn]
  dsimp [A, B]
  field_simp [hq]
  ring

/-- Constant receiving size is a different case: the product is quadratic, with nonzero
quadratic coefficient precisely when both numerator slopes are nonzero. -/
theorem backwardRate_const_size {ι : Type*} {ν : ι → ℝ → ℝ} {m : ι → ι → ℝ → ℝ}
    {i j : ι} {a b c d p t : ℝ} (hm : m j i t = a + b * t) (hj : ν j t = c + d * t)
    (hi : ν i t = p) (hp : p ≠ 0) :
    backwardRate ν m i j t = a * c / p + ((a * d + b * c) / p) * t + (b * d / p) * t ^ 2 ∧
      (b * d / p ≠ 0 ↔ b ≠ 0 ∧ d ≠ 0) := by
  constructor
  · rw [backwardRate, hm, hj, hi]
    ring
  · simp [hp]

/-- On a bounded epoch the joint law of all event-channel counts is the product of the
Poisson laws of their intensity masses. Each channel may query a different measurable set. -/
theorem epochLaw_counts {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : ι → ℝ → ℝ)
    (m : ι → ι → ℝ → ℝ) (l : ι → ℕ) (τ T : ℝ) (hT : τ ≤ T)
    (hi : ∀ e, IntervalIntegrable (eventRate ν m l e) volume τ T)
    (B : Channel ι → Set ℝ) (hB : ∀ e, MeasurableSet (B e)) :
    (epochLaw ν m l τ T hT hi).map (fun η e => η e (B e)) = Measure.pi fun e =>
      (poissonMeasure ((epochIntensity (eventRate ν m l e) τ T) (B e)).toNNReal).map
        (Nat.cast : ℕ → ℝ≥0∞) := by
  let _ e := finite_epochIntensity hT (hi e)
  rw [epochLaw, Measure.pi_map_pi (fun e => (Measure.measurable_coe (hB e)).aemeasurable)]
  simp_rw [MathlibExt.Probability.PoissonPointProcess.map_apply_eq_poissonMeasure _ (hB _)]

/-- The CDF of a particular event clock equals the integral of its density in age, whether the
clock is pair coalescence or directed migration, even if it has mass at infinity. -/
theorem channel_wait_cdf {ι : Type*} (ν : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) (l : ι → ℕ)
    (e : Channel ι) {τ t : ℝ} (hν : ∀ i s, τ ≤ s → 0 < ν i s)
    (hm : ∀ i j s, τ ≤ s → 0 ≤ m i j s)
    (hi : ∀ s ≥ τ, IntervalIntegrable (eventRate ν m l e) volume τ s) (ht : τ ≤ t) :
    volume.real {u | wait (eventRate ν m l e) τ u ≤ ENNReal.ofReal (t - τ)} =
      ∫ s in τ..t, eventDensity (eventRate ν m l e) τ s := by
  let h := eventRate ν m l e
  have hp : ∀ s ≥ τ, 0 ≤ h s := fun s hs =>
    eventRate_nonneg (fun i => hν i s hs) (fun i j => hm i j s hs) l e
  have hc : {u | wait h τ u ≤ ENNReal.ofReal (t - τ)} =
      {u | ENNReal.ofReal (t - τ) < wait h τ u}ᶜ := by ext; simp
  rw [integral_eventDensity hp hi ht]
  change volume.real {u | wait h τ u ≤ _} = _
  rw [hc, probReal_compl_eq_one_sub (measurableSet_lt measurable_const (measurable_wait hp hi)),
    measureReal_def, volume_wait_gt hp hi ht, survival, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Finite limiting cumulative intensity leaves strictly positive probability at the
non-event value, not a missing normalization constant in the finite-time density. -/
theorem volume_wait_top_of_finite_intensity {h : ℝ → ℝ} {τ L : ℝ} (hp : ∀ s ≥ τ, 0 ≤ h s)
    (hi : ∀ s ≥ τ, IntervalIntegrable h volume τ s)
    (hL : Tendsto (fun t => ∫ s in τ..t, h s) atTop (𝓝 L)) :
    volume {u | wait h τ u = ⊤} = ENNReal.ofReal (Real.exp (-L)) :=
  volume_wait_top_of_tendsto hp hi (Real.continuous_exp.continuousAt.tendsto.comp hL.neg)

/-- Closed-form increment for Eq. 5 on a segment where the affine denominator stays positive.
The primitive has a logarithmic term, even for a negative nonzero denominator slope. -/
theorem integral_affine_reciprocal (A B C p q u v : ℝ) (hq : q ≠ 0)
    (hpos : ∀ x ∈ uIcc u v, 0 < p + q * x) :
    let F := fun x => A * x + B * x ^ 2 / 2 + C / q * Real.log (p + q * x)
    (∫ x in u..v, A + B * x + C / (p + q * x)) = F v - F u := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    have hid := hasDerivAt_id x
    have hd := ((hid.const_mul A).add (((hid.pow 2).const_mul B).div_const 2)).add
      ((((hid.const_mul q).const_add p).log (hpos x hx).ne').const_mul (C / q))
    apply hd.congr_deriv
    dsimp
    field_simp [hq, (hpos x hx).ne']
  · apply ContinuousOn.intervalIntegrable
    exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
      (continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        (fun x hx => (hpos x hx).ne'))

/-- Closed-form increment in the constant-denominator case of Eq. 5. The primitive is cubic
when the quadratic coefficient is nonzero. -/
theorem integral_quadratic (A B C u v : ℝ) :
    let F := fun x => A * x + B * x ^ 2 / 2 + C * x ^ 3 / 3
    (∫ x in u..v, A + B * x + C * x ^ 2) = F v - F u := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    have hid := hasDerivAt_id x
    apply (((hid.const_mul A).add (((hid.pow 2).const_mul B).div_const 2)).add
      (((hid.pow 3).const_mul C).div_const 3)).congr_deriv
    dsimp
    ring
  · exact (by fun_prop : Continuous (fun x : ℝ => A + B * x + C * x ^ 2)).intervalIntegrable _ _

/-- Backward `i → j` is the *incoming* fraction in `i` per unit time. Multiplying it by the
recipient's size recovers the forward flow from `j`; dividing this flow by `ν j` instead would
recover the emigration fraction, which is generally different. -/
theorem backwardRate_balance {ι : Type*} (ν : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ)
    (i j : ι) (t : ℝ) (hi : 0 < ν i t) :
    backwardRate ν m i j t * ν i t = m j i t * ν j t :=
  div_mul_cancel₀ _ hi.ne'

/-- With a common forward emigration fraction from both daughter labels, a lineage's backward
rates to these labels sum to the rate for the unsplit parent of their combined size. -/
theorem backwardRate_split_sum {ι : Type*} {ν : ι → ℝ → ℝ} {m : ι → ι → ℝ → ℝ}
    (i j k parent : ι) (t : ℝ) (hν : ν parent t = ν j t + ν k t)
    (hj : m j i t = m parent i t) (hk : m k i t = m parent i t) :
    backwardRate ν m i j t + backwardRate ν m i k t = backwardRate ν m i parent t := by
  simp only [backwardRate, hj, hk, hν, mul_add, add_div]

/-- A finite next wait comes from an event channel attaining the minimum. Only a wait ending by
`T` belongs to this epoch: a larger one crosses the boundary, where the rates must be restarted. -/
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

/-- The independent Poisson measures and the independent inverse-transform clocks give the
same first-event tail: no channel has any points in the epoch iff the race survives, in law. -/
theorem epochLaw_zero_eq_race {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) (l : ι → ℕ) {τ T : ℝ} (hT : τ ≤ T)
    (hν : ∀ i s, τ ≤ s → 0 < ν i s) (hm : ∀ i j s, τ ≤ s → 0 ≤ m i j s)
    (hi : ∀ e s, τ ≤ s → IntervalIntegrable (eventRate ν m l e) volume τ s) :
    epochLaw ν m l τ T hT (fun e => hi e T hT) {η | ∀ e, η e univ = 0} =
      volume {u | ENNReal.ofReal (T - τ) < nextWait (eventRate ν m l) τ u} := by
  have hp : ∀ e s, τ ≤ s → 0 ≤ eventRate ν m l e s := fun e s hs =>
    eventRate_nonneg (fun i => hν i s hs) (fun i j => hm i j s hs) l e
  let _ e := finite_epochIntensity hT (hi e T hT)
  rw [epochLaw, volume_nextWait_gt hp hi hT]
  have he : {η : Channel ι → Measure ℝ | ∀ e, η e univ = 0} =
      univ.pi (fun _ => {ζ | ζ univ = 0}) := by ext; simp
  rw [he, Measure.pi_pi]
  simp_rw [poisson_zero_eq_wait_tail (hp _) (hi _) hT, volume_wait_gt (hp _) (hi _) hT, survival]
  rw [← Finset.sum_neg_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
  exact fun _ _ => (Real.exp_pos _).le

/-- A change of time unit multiplies ages and scaled sizes by `c`, divides emigration
fractions per time unit by `c`, and divides both kinds of event rate by `c`. -/
theorem eventRate_rescale {ι : Type*} (ν : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) (l : ι → ℕ)
    (e : Channel ι) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    eventRate (fun i s => c * ν i (s / c)) (fun i j s => m i j (s / c) / c) l e (t * c) =
      eventRate ν m l e t / c := by
  rcases e with i | ⟨⟨i, j⟩, _⟩
  · simp [eventRate, hc.ne', div_mul_eq_div_div_swap]
  · simp only [eventRate, backwardRate, mul_div_cancel_right₀ _ hc.ne']
    field_simp [hc.ne']

/-- For the two-lineage channel the survival and finite-event density involve the *integral*
of the reciprocal population size, not the reciprocal size at the observation age times the
elapsed time. The conditional clock starts at `τ`; the usual present-day formula takes `τ = 0`. -/
theorem pair_coalescence_law {ι : Type*} (ν : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) (l : ι → ℕ)
    (i : ι) (hl : l i = 2) {τ t : ℝ} (ht : τ ≤ t) (hν : ∀ s ≥ τ, 0 < ν i s)
    (hi : ∀ s ≥ τ, IntervalIntegrable (fun x => (ν i x)⁻¹) volume τ s) :
    let h := eventRate ν m l (.inl i)
    volume {u | ENNReal.ofReal (t - τ) < wait h τ u} =
      ENNReal.ofReal (Real.exp (-(∫ x in τ..t, (ν i x)⁻¹))) ∧
    eventDensity h τ t = (ν i t)⁻¹ * Real.exp (-(∫ x in τ..t, (ν i x)⁻¹)) := by
  have he : eventRate ν m l (.inl i) = fun s => (ν i s)⁻¹ := by
    funext s
    simp [eventRate, hl, one_div]
  simp only [he]
  exact ⟨volume_wait_gt (fun s hs => (inv_pos.mpr (hν s hs)).le) hi ht, rfl⟩

/-- For a single lineage in `i`, the clock towards `j` uses the reversed flow in both places:
inside the survival integral and as the factor in the finite-event density. -/
theorem lineage_migration_law {ι : Type*} (ν : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) (l : ι → ℕ)
    (i j : ι) (hij : i ≠ j) (hl : l i = 1) {τ t : ℝ} (ht : τ ≤ t)
    (hν : ∀ k s, τ ≤ s → 0 < ν k s) (hm : ∀ s ≥ τ, 0 ≤ m j i s)
    (hi : ∀ s ≥ τ, IntervalIntegrable (backwardRate ν m i j) volume τ s) :
    let h := eventRate ν m l (.inr ⟨(i, j), hij⟩)
    volume {u | ENNReal.ofReal (t - τ) < wait h τ u} =
      ENNReal.ofReal (Real.exp (-(∫ x in τ..t, backwardRate ν m i j x))) ∧
    eventDensity h τ t =
      backwardRate ν m i j t * Real.exp (-(∫ x in τ..t, backwardRate ν m i j x)) := by
  have he : eventRate ν m l (.inr ⟨(i, j), hij⟩) = backwardRate ν m i j := by
    funext s
    simp [eventRate, hl]
  simp only [he]
  exact ⟨volume_wait_gt (fun s hs => div_nonneg (mul_nonneg (hm s hs) (hν j s hs).le)
    (hν i s hs).le) hi ht, rfl⟩

end Biology.Coalescent.AncestralHazards
