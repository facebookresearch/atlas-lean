/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Process.FiniteDimensionalLaws
import MathlibExt.Probability.Distributions.GaussianCdf
import MathlibExt.Probability.Process.BrownianStrongMarkovMapISupEqMapAbs
import MathlibExt.Probability.Process.Girsanov
import MathlibExt.Probability.Statistics.Contiguity

/-!
# First passage in the Gerstein–Mandelbrot neuron model

The displacement has drift `c` toward the threshold and variance `2t` at time `t`.
We compute the finite-time crossing probability by tilting the reflected Brownian endpoint
law, then differentiate it on positive times. This does not assume eventual firing.

## References

* [G. L. Gerstein and B. Mandelbrot, *Random walk models for the spike activity of a single
  neuron* (Eq. (9), p. 52; driftless case Eq. (6), p. 50)][gerstein1964randomwalk] gives the model
  and its interspike density. Here positive drift is toward the threshold, rather than away from it.
-/

namespace WantedExt.Biology.Neuroscience.GersteinMandelbrotWanted

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

variable {Ω : Type*}

@[expose] public section

/-- The **interspike interval** (first-passage infimum): Mathlib's `hittingAfter` of the
displacement `c t + √2 B(t)` to `[z₀, ∞)` starting from `0`, taking values in `WithTop ℝ≥0` (`⊤`
if the hit set `{t ≥ 0 | z₀ ≤ c t + √2 B(t)}` is empty). For an arbitrary path this is the
infimum of the hit set (not necessarily attained at that time, e.g. for a discontinuous path below
`z₀` at `0` and above `z₀` for all `t > 0`); for continuous paths it is the first hitting time. -/
noncomputable def firstPassageTime (z₀ c : ℝ) (B : ℝ≥0 → Ω → ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter (fun t ω => c * t + √2 * B t ω) (Set.Ici z₀) 0

/-- **Inverse Gaussian first-passage density.** The function
`z₀ (4π)^{-1/2} T^{-3/2} exp(-(z₀ - cT)² / (4T))` of all real `z₀`, `c` and `T`. For `z₀ > 0` it
is, on times `T > 0`, the density of the finite values of the first passage time of
`c t + √2 B(t)` to `z₀` (`measure_firstPassageTime_mem_Icc`). Its total mass on `T > 0` is `1`
when `c ≥ 0`; with negative drift `c < 0` it is a subprobability density of total mass
`exp(c z₀) < 1`, the remaining mass being at `⊤` (paths that never reach the threshold). Outside
this domain the formula is not a density: at `z₀ = -1`, `c = 0`, `T = 1` it is negative. -/
noncomputable def isiDensity (z₀ c T : ℝ) : ℝ :=
  z₀ / √(4 * π) * T ^ (-(3 / 2 : ℝ)) * exp (-(z₀ - c * T) ^ 2 / (4 * T))

end

open Set Filter Topology
open scoped ENNReal

private abbrev window (t : ℝ≥0) := Icc (0 : ℝ≥0) t

private noncomputable def peak (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  ⨆ s : window t, X s ω

-- The maximum is measurable using only countably many coordinates on the time window.
private lemma peak_sampled {X : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) (ω : Ω)
    {d : ℕ → window t} (hd : DenseRange d) (hc : Continuous (X · ω)) :
    peak X t ω = ⨆ n, X (d n) ω := by
  have : Nonempty (window t) := ⟨d 0⟩
  let f (s : window t) := X s ω
  have hf : Continuous f := hc.comp continuous_subtype_val
  have hb := (isCompact_range hf).bddAbove
  have hbd : BddAbove (range (f ∘ d)) := hb.mono (range_comp_subset_range _ _)
  apply le_antisymm
  · refine ciSup_le fun s ↦ ?_
    exact hd.induction_on s (isClosed_le hf continuous_const) (fun n ↦ le_ciSup hbd n)
  · exact ciSup_le fun n ↦ le_ciSup hb (d n)

private noncomputable def samples (t : ℝ≥0) : ℕ → window t :=
  have : Nonempty (window t) := ⟨⟨0, le_rfl, zero_le⟩⟩
  TopologicalSpace.denseSeq _

private lemma dense_samples (t : ℝ≥0) : DenseRange (samples t) := by
  have : Nonempty (window t) := ⟨⟨0, le_rfl, zero_le⟩⟩
  exact TopologicalSpace.denseRange_denseSeq _

variable {B : ℝ≥0 → Ω → ℝ}

section

variable [MeasurableSpace Ω] {P : Measure Ω}

private lemma peak_aemeasurable {X : ℝ≥0 → Ω → ℝ} (hm : ∀ s, AEMeasurable (X s) P)
    (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) (t : ℝ≥0) : AEMeasurable (peak X t) P :=
  (AEMeasurable.iSup fun n ↦ hm (samples t n)).congr <|
    hc.mono fun ω h ↦ (peak_sampled t ω (dense_samples t) h).symm

private noncomputable def weight (m : ℝ) (t : ℝ≥0) (x : ℝ) :=
  ENNReal.ofReal (exp (m * x - m ^ 2 * t / 2))

private lemma measurable_weight (m : ℝ) (t : ℝ≥0) : Measurable (weight m t) := by
  unfold weight
  fun_prop

-- On the sampled time window the centered tilted process has the original path law.
private lemma sampled_tilt (hB : IsBrownianReal B P) (m : ℝ) (t : ℝ≥0)
    (d : ℕ → ℝ≥0) (hd : ∀ n, d n ≤ t) :
    IdentDistrib (fun ω n ↦ B (d n) ω) (fun ω n ↦ B (d n) ω - m * d n)
      P (P.withDensity (weight m t ∘ B t)) := by
  classical
  let Q := P.withDensity (weight m t ∘ B t)
  have hprob := (hB.hasLaw_eval t).isProbabilityMeasure
  have hX : AEMeasurable (fun ω n ↦ B (d n) ω) P := .of_eval fun _ ↦ hB.aemeasurable _
  have hY : AEMeasurable (fun ω n ↦ B (d n) ω - m * d n) Q :=
    .of_eval fun _ ↦ ((hB.aemeasurable _).mono_ac (withDensity_absolutelyContinuous ..)).sub_const _
  refine ⟨hX, hY, (isProjectiveLimit_map hX).unique ?_⟩
  intro I
  rw [isProjectiveLimit_map hY I]
  let J := I.image d
  let proj (x : J → ℝ) (i : I) := x ⟨d i, Finset.mem_image_of_mem _ i.2⟩
  have hm : Measurable proj := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hl := MathlibExt.Probability.GirsanovWanted.IsBrownianReal.hasLaw_sub_drift_withDensity
    hB m t J (by rintro _ hx; obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx; exact hd n)
  exact ((hl.identDistrib (hB.hasLaw J)).comp hm).map_eq

private lemma measure_drift_peak (hB : IsBrownianReal B P) (hc : ∀ ω, Continuous (B · ω))
    (L m : ℝ) (t : ℝ≥0) :
    P {ω | L ≤ peak (fun s ω ↦ B s ω + m * s) t ω} =
      (P.withDensity (weight m t ∘ B t)) {ω | L ≤ peak B t ω} := by
  let d := samples t
  let E : Set (ℕ → ℝ) := {x | L ≤ ⨆ n, x n + m * (d n : ℝ≥0)}
  have hE : MeasurableSet E := measurableSet_le measurable_const
    (Measurable.iSup fun n ↦ (measurable_pi_apply n).add_const _)
  have h := (sampled_tilt hB m t (fun n ↦ d n) (fun n ↦ (d n).2.2)).measure_mem_eq hE
  have h1 ω := peak_sampled (X := fun s ω ↦ B s ω + m * s) t ω (dense_samples t)
    ((hc ω).add (continuous_const.mul NNReal.continuous_coe))
  have h2 ω := peak_sampled t ω (dense_samples t) (hc ω)
  simpa only [E, preimage_ofPred_eq, sub_add_cancel, h1, h2, d] using h

-- Below the barrier, reflection identifies the endpoint law on paths which hit with
-- the reflection of the unrestricted Gaussian upper tail.
private lemma reflected_endpoints (hB : IsBrownianReal B P) (hc : ∀ ω, Continuous (B · ω))
    {L : ℝ} (hL : 0 ≤ L) {t : ℝ≥0} (ht : 0 < t) :
    (((P.restrict {ω | L ≤ peak B t ω}).map (B t)).restrict (Iic L)) =
      ((gaussianReal 0 t).restrict (Ici L)).map (2 * L - ·) := by
  have := (hB.hasLaw_eval t).isProbabilityMeasure
  apply Measure.ext_of_Iic
  intro u
  rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic,
    Measure.map_apply_of_aemeasurable (hB.aemeasurable t).restrict measurableSet_Iic,
    Measure.restrict_apply₀ ((hB.aemeasurable t).restrict.nullMeasurable measurableSet_Iic),
    Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.restrict_apply' measurableSet_Ici]
  have he := MathlibExt.Probability.BrownianStrongMarkovWanted.IsBrownianReal.reflection_principle
    hB hc ht hL (min_le_right u L)
  rw [inter_comm]
  refine he.trans (((hB.hasLaw_eval t).measure_eq (p := (2 * L - min u L ≤ ·))
    measurableSet_Ici).trans ?_)
  congr 1
  ext x
  change 2 * L - min u L ≤ x ↔ 2 * L - x ≤ u ∧ L ≤ x
  grind

-- Above the barrier the endpoint alone witnesses the crossing.
private lemma upper_endpoints (hB : IsBrownianReal B P) (hc : ∀ ω, Continuous (B · ω))
    (L : ℝ) (t : ℝ≥0) :
    (((P.restrict {ω | L ≤ peak B t ω}).map (B t)).restrict (Ioi L)) =
      (gaussianReal 0 t).restrict (Ioi L) := by
  ext S hS
  have hSI := hS.inter (measurableSet_Ioi (a := L))
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS,
    Measure.map_apply_of_aemeasurable (hB.aemeasurable t).restrict hSI,
    Measure.restrict_apply₀ ((hB.aemeasurable t).restrict.nullMeasurable hSI), inter_eq_left.mpr]
  · exact (hB.hasLaw_eval t).measure_eq hSI
  · intro ω hω
    have hc' := (hc ω).comp (continuous_subtype_val (p := (· ∈ window t)))
    exact hω.2.le.trans (le_ciSup (isCompact_range hc').bddAbove (⟨t, zero_le, le_rfl⟩ : window t))

private lemma reflected_weight (L m : ℝ) (t : ℝ≥0) (x : ℝ) :
    weight m t (2 * L - x) = ENNReal.ofReal (exp (2 * m * L)) * weight (-m) t x := by
  unfold weight
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  congr 2
  ring

private lemma tilted_tail (L m : ℝ) (t : ℝ≥0) :
    ∫⁻ x in Ioi L, weight m t x ∂gaussianReal 0 t = gaussianReal (m * t) t (Ioi L) := by
  rw [← MathlibExt.Probability.Statistics.Contiguity.gaussianReal_withDensity_exp,
    withDensity_apply _ measurableSet_Ioi]
  rfl

private lemma drift_crossing_mass (hB : IsBrownianReal B P) (hc : ∀ ω, Continuous (B · ω))
    {L : ℝ} (hL : 0 ≤ L) (m : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    P {ω | L ≤ peak (fun s ω ↦ B s ω + m * s) t ω} =
      ENNReal.ofReal (exp (2 * m * L)) * gaussianReal (-m * t) t (Ioi L) +
        gaussianReal (m * t) t (Ioi L) := by
  let H := {ω | L ≤ peak B t ω}
  let ν := (P.restrict H).map (B t)
  have hH : NullMeasurableSet H P :=
    nullMeasurableSet_le aemeasurable_const (peak_aemeasurable hB.aemeasurable hB.cont t)
  have hν : (P.withDensity (weight m t ∘ B t)) H = ∫⁻ x, weight m t x ∂ν := by
    rw [withDensity_apply₀ _ hH, lintegral_map' (measurable_weight ..).aemeasurable
      (hB.aemeasurable t).restrict]
    rfl
  have hl := reflected_endpoints hB hc hL ht
  have hu := upper_endpoints hB hc L t
  change ν.restrict (Iic L) = _ at hl
  change ν.restrict (Ioi L) = _ at hu
  have hsplit := Measure.restrict_add_restrict_compl (μ := ν) (measurableSet_Iic (a := L))
  rw [compl_Iic, hl, hu] at hsplit
  have := nullSingletonClass_gaussianReal (μ := 0) ht.ne'
  rw [measure_drift_peak hB hc, hν, ← hsplit, lintegral_add_measure,
    lintegral_map (measurable_weight ..) (by fun_prop), ← restrict_Ioi_eq_restrict_Ici,
    show (fun x ↦ weight m t (2 * L - x)) = _ from funext (reflected_weight L m t),
    lintegral_const_mul _ (measurable_weight ..), tilted_tail, tilted_tail]

end

private noncomputable def tail (L m t : ℝ) :=
  1 - cdf (gaussianReal 0 1) ((L - m * t) / √t)

private noncomputable def crossing (L m t : ℝ) := exp (2 * m * L) * tail L (-m) t + tail L m t

private lemma gaussian_tail (L m : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    (gaussianReal (m * t) t).real (Ioi L) = tail L m t := by
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    cdf_gaussianReal_eq_std _ _ ht.ne']
  rfl

private lemma deriv_tail (L m : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (tail L m)
      (gaussianPDFReal 0 1 ((L - m * t) / √t) * ((L + m * t) / (2 * √t ^ 3))) t := by
  have hs := sqrt_pos.mpr ht
  have h := ((hasDerivAt_const t L).sub ((hasDerivAt_id t).const_mul m)).div
    (hasDerivAt_sqrt ht.ne') hs.ne'
  have h' := (hasDerivAt_const t 1).sub ((hasDerivAt_stdNormal_cdf _).comp t h)
  convert h' using 1
  · rfl
  simp only [id_eq, mul_one, zero_sub, Pi.div_apply, Pi.sub_apply]
  generalize gaussianPDFReal 0 1 ((L - m * t) / √t) = p
  field_simp
  rw [sq_sqrt ht.le]
  ring

private lemma reflected_pdf (L m : ℝ) {t : ℝ} (ht : 0 < t) :
    exp (2 * m * L) * gaussianPDFReal 0 1 ((L - -m * t) / √t) =
      gaussianPDFReal 0 1 ((L - m * t) / √t) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_left_comm, ← exp_add]
  congr 2
  rw [div_pow, div_pow, sq_sqrt ht.le]
  field_simp
  ring

private lemma deriv_crossing (L m : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (crossing L m) (gaussianPDFReal 0 1 ((L - m * t) / √t) * L / √t ^ 3) t := by
  have h := ((deriv_tail L (-m) ht).const_mul (exp (2 * m * L))).add (deriv_tail L m ht)
  convert h using 1
  · rfl
  rw [← mul_assoc, reflected_pdf L m ht]
  ring

private lemma deriv_scaled (z c : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (crossing (z / √2) (c / √2)) (isiDensity z c t) t := by
  have h := deriv_crossing (z / √2) (c / √2) ht
  have harg : (z / √2 - c / √2 * t) / √t = (z - c * t) / (√2 * √t) := by ring
  have he : -((z - c * t) / (√2 * √t)) ^ 2 / 2 = -(z - c * t) ^ 2 / (4 * t) := by
    rw [div_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_sqrt ht.le]
    ring
  have hnorm : √(4 * π) = √2 * √(2 * π) := by
    rw [← sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  convert h using 1
  simp only [isiDensity, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, harg, he,
    rpow_neg ht.le, rpow_div_two_eq_sqrt _ ht.le, rpow_ofNat, hnorm]
  ring

-- For a continuous trajectory the hit set is closed, so a finite first passage is attained.
private lemma hitting_le_iff {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (hc : Continuous (X · ω))
    (z : ℝ) (t : ℝ≥0) : hittingAfter X (Ici z) 0 ω ≤ t ↔ ∃ s ≤ t, z ≤ X s ω := by
  constructor
  · let S : Set ℝ≥0 := {s | 0 ≤ s ∧ z ≤ X s ω}
    intro h
    by_cases hn : S.Nonempty
    · have he : hittingAfter X (Ici z) 0 ω = (sInf S : ℝ≥0) := ite_eq_left hn
      have hclosed : IsClosed S := isClosed_Ici.inter (isClosed_Ici.preimage hc)
      exact ⟨sInf S, WithTop.coe_le_coe.mp (he ▸ h), (hclosed.csInf_mem hn (OrderBot.bddBelow S)).2⟩
    · have he : hittingAfter X (Ici z) 0 ω = ⊤ := ite_eq_right hn
      exact ((WithTop.coe_lt_top t).not_ge (he ▸ h)).elim
  · rintro ⟨s, hs, hz⟩
    exact (hittingAfter_le_of_mem (zero_le (a := s)) hz).trans (WithTop.coe_le_coe.mpr hs)

private lemma le_peak_iff {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (hc : Continuous (X · ω))
    (L : ℝ) (t : ℝ≥0) : L ≤ peak X t ω ↔ ∃ s ≤ t, L ≤ X s ω := by
  have : Nonempty (window t) := ⟨⟨t, zero_le, le_rfl⟩⟩
  have hK := isCompact_range (hc.comp (continuous_subtype_val (p := (· ∈ window t))))
  constructor
  · intro h
    obtain ⟨s, hs⟩ := hK.sSup_mem (range_nonempty _)
    exact ⟨s, s.2.2, h.trans_eq hs.symm⟩
  · rintro ⟨s, hs, hz⟩
    exact hz.trans (le_ciSup hK.bddAbove (⟨s, zero_le, hs⟩ : window t))

private lemma passage_le_peak {ω : Ω} (hc : Continuous (B · ω)) (z c : ℝ) (t : ℝ≥0) :
    firstPassageTime z c B ω ≤ t ↔
      z / √2 ≤ peak (fun s ω ↦ B s ω + (c / √2) * s) t ω := by
  rw [firstPassageTime, hitting_le_iff (by fun_prop), le_peak_iff (by fun_prop)]
  congr! 2 with s hs
  rw [div_le_iff₀ (by positivity)]
  field_simp
  rw [add_comm (c * s)]

private lemma value_at_passage {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (hc : Continuous (X · ω))
    {z : ℝ} (h0 : X 0 ω < z) {t : ℝ≥0} (ht : hittingAfter X (Ici z) 0 ω = t) : X t ω = z := by
  obtain ⟨s, hst, hs⟩ := (hitting_le_iff hc z t).mp ht.le
  have hts : t ≤ s := WithTop.coe_le_coe.mp <|
    ht ▸ (hittingAfter_le_of_mem (zero_le (a := s)) hs : hittingAfter X (Ici z) 0 ω ≤ s)
  obtain rfl := le_antisymm hst hts
  refine le_antisymm (le_of_not_gt fun h ↦ ?_) hs
  obtain ⟨u, hu, he⟩ := intermediate_value_Ioo (a := 0) (b := s) zero_le hc.continuousOn
    (show z ∈ Ioo (X 0 ω) (X s ω) from ⟨h0, h⟩)
  have hle : hittingAfter X (Ici z) 0 ω ≤ u := hittingAfter_le_of_mem zero_le he.ge
  rw [ht, WithTop.coe_le_coe] at hle
  exact hu.2.not_ge hle

variable [MeasurableSpace Ω] {P : Measure Ω}

private lemma passage_ne_ae (hB : IsBrownianReal B P) {z : ℝ} (hz : 0 < z) (c : ℝ)
    {t : ℝ≥0} (ht : 0 < t) : ∀ᵐ ω ∂P, firstPassageTime z c B ω ≠ t := by
  have := nullSingletonClass_gaussianReal (μ := 0) ht.ne'
  have hn := ((hB.hasLaw_eval t).ae_iff (p := (· ≠ (z - c * t) / √2))
    (measurableSet_setOfPred.mp (measurableSet_singleton _).compl)).mpr (Measure.ae_ne _ _)
  filter_upwards [hn, hB.cont, hB.eval_zero_ae_eq_zero] with ω hne hc h0
  intro he
  have hv := value_at_passage (X := fun s ω ↦ c * s + √2 * B s ω) (ω := ω) (by fun_prop)
    (by simpa [h0] using hz) he
  apply hne
  apply (eq_div_iff (by positivity)).mpr
  linarith

private lemma passage_event (hB : IsBrownianReal B P) (z c : ℝ) (t : ℝ≥0) :
    NullMeasurableSet {ω | firstPassageTime z c B ω ≤ t} P := by
  have h := peak_aemeasurable (X := fun s ω ↦ B s ω + c / √2 * s)
    (fun s ↦ (hB.aemeasurable s).add_const _) (hB.cont.mono fun ω hc ↦ by fun_prop) t
  exact (nullMeasurableSet_le (aemeasurable_const (b := z / √2)) h).congr
    (hB.cont.mono fun ω hc ↦ (passage_le_peak hc z c t).symm)

private lemma passage_cdf (hB : IsBrownianReal B P) {z : ℝ} (hz : 0 < z) (c : ℝ)
    {t : ℝ≥0} (ht : 0 < t) : P.real {ω | firstPassageTime z c B ω ≤ t} =
      crossing (z / √2) (c / √2) t := by
  classical
  -- Use a continuous path everywhere for reflection; this changes no event mass.
  let C s ω := if Continuous (B · ω) then B s ω else 0
  have hc ω : Continuous (C · ω) := by
    by_cases h : Continuous (B · ω) <;> simp [C, h, continuous_const]
  have hC : IsBrownianReal C P :=
    ⟨hB.toIsPreBrownianReal.congr (fun s ↦ hB.cont.mono fun ω h ↦ by simp [C, h]),
      .of_forall hc⟩
  have he : {ω | firstPassageTime z c B ω ≤ t} =ᵐ[P]
      {ω | z / √2 ≤ peak (fun s ω ↦ C s ω + c / √2 * s) t ω} := by
    filter_upwards [hB.cont] with ω h
    simpa [peak, C, h] using passage_le_peak h z c t
  have := (hB.hasLaw_eval t).isProbabilityMeasure
  rw [measureReal_congr he, Measure.real, drift_crossing_mass hC hc (by positivity) _ ht,
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (exp_pos _).le]
  change _ * (gaussianReal _ t).real (Ioi _) + (gaussianReal _ t).real (Ioi _) = _
  rw [gaussian_tail _ _ ht, gaussian_tail _ _ ht]
  rfl

private lemma integral_density {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (z c : ℝ) :
    (∫ t in a..b, isiDensity z c t) =
      crossing (z / √2) (c / √2) b - crossing (z / √2) (c / √2) a := by
  have hpos {t} (ht : t ∈ uIcc a b) := ha.trans_le ((uIcc_of_le hab ▸ ht : t ∈ Icc a b).1)
  have hcont : ContinuousOn (isiDensity z c) (uIcc a b) := by
    intro t ht
    have hne := (hpos ht).ne'
    have hpow := Real.continuousAt_rpow_const t (-(3 / 2 : ℝ)) (.inl hne)
    have hexp : ContinuousAt (fun x : ℝ ↦ exp (-(z - c * x) ^ 2 / (4 * x))) t := by
      fun_prop (disch := exact mul_ne_zero (by norm_num) hne)
    exact ((continuousAt_const.mul hpow).mul hexp).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ deriv_scaled z c (hpos ht))
    hcont.intervalIntegrable

/-- **Gerstein–Mandelbrot interspike-interval law** (Gerstein and Mandelbrot 1964). Let `P` be a
probability measure, `B` a standard real Brownian motion under `P` (`IsBrownianReal B P`),
`z₀ > 0` the distance to threshold and `c ∈ ℝ` the drift towards it, and let the first passage
time of `c t + √2 B(t)` to `[z₀, ∞)` take values in `WithTop ℝ≥0` (`⊤` when the threshold is never
reached). Then for all `a, b : ℝ≥0` with `0 < a ≤ b`, the probability that the first passage time
lies in `[a, b]` equals `∫_a^b z₀ (4π)^{-1/2} T^{-3/2} exp(-(z₀ - cT)² / (4T)) dT`.

Source: G. L. Gerstein and B. Mandelbrot, "Random walk models for the spike activity of a single
neuron", Biophys. J. 4 (1964) 41–68. -/
public theorem measure_firstPassageTime_mem_Icc (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (z₀ c : ℝ) (hz₀ : 0 < z₀) (a b : ℝ≥0)
    (ha : 0 < a) (hab : a ≤ b) :
    P {ω | firstPassageTime z₀ c B ω ∈ Set.Icc (a : WithTop ℝ≥0) b} =
      ENNReal.ofReal (∫ T in (a : ℝ)..(b : ℝ), isiDensity z₀ c T) := by
  let D (t : ℝ≥0) := {ω | firstPassageTime z₀ c B ω ≤ t}
  have hm : D a ⊆ D b := fun ω h ↦ h.trans (WithTop.coe_le_coe.mpr hab)
  have he : {ω | firstPassageTime z₀ c B ω ∈ Icc (a : WithTop ℝ≥0) b} =ᵐ[P] D b \ D a := by
    filter_upwards [passage_ne_ae hB hz₀ c ha] with ω h
    change (a ≤ firstPassageTime z₀ c B ω ∧ firstPassageTime z₀ c B ω ≤ b) ↔
      firstPassageTime z₀ c B ω ≤ b ∧ ¬ firstPassageTime z₀ c B ω ≤ a
    grind
  rw [measure_congr he, measure_sdiff hm (passage_event hB z₀ c a) (measure_ne_top _ _),
    integral_density (NNReal.coe_pos.mpr ha) (NNReal.coe_le_coe.mpr hab),
    ← passage_cdf hB hz₀ c (ha.trans_le hab), ← passage_cdf hB hz₀ c ha,
    ENNReal.ofReal_sub _ measureReal_nonneg, ofReal_measureReal, ofReal_measureReal]

end WantedExt.Biology.Neuroscience.GersteinMandelbrotWanted
