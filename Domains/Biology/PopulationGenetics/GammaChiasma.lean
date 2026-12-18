/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.GammaMoments
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Probability.Independence.Integration
import MathlibExt.Probability.Distributions.Gamma
import MathlibExt.Probability.Distributions.PoissonKernel

/-!
# Two-sided stationary gamma chiasma construction and calibration

The theorem `gamma_chiasma_calibration` gives joint stationarity of the gamma chiasma window
counts, the one-Morgan obligate mean at shape one, and the calibration likelihood bounds.
-/

@[expose] public section

namespace WantedExt.Biology.GammaChiasmaWanted

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- A chromatid is its homolog label followed by its sister label. -/
abbrev Chromatid := Bool × Bool

/-- Coordinates for the origin-containing gap, its uniform fractional position, the two
outward gap sequences, the chiasma choices, and independent bivalent segregations. -/
abbrev Sample := ℝ × ℝ × ((Bool × ℕ) → ℝ) ×
  ((Bool × ℕ) → Chromatid) × (ℕ → Chromatid)

/-- Independent coordinates. For positive shape `v` and rate `r`, the gap containing a
stationary origin has the length-biased law `Gamma(v + 1, r)`; the origin is uniform in it.
Ordinary gaps have law `Gamma(v, r)`. Each chiasma chooses one sister from each homolog
uniformly; each bivalent independently segregates one of its four chromatids. -/
noncomputable def modelMeasure (v r : ℝ) : Measure Sample :=
  (gammaMeasure (v + 1) r).prod
    ((volume.restrict (Icc (0 : ℝ) 1)).prod
      ((Measure.infinitePi fun _ : Bool × ℕ => gammaMeasure v r).prod
        ((Measure.infinitePi fun _ : Bool × ℕ => uniformOn (univ : Set Chromatid)).prod
          (Measure.infinitePi fun _ : ℕ => uniformOn (univ : Set Chromatid)))))

def gap (side : Bool) (n : ℕ) (ω : Sample) : ℝ := ω.2.2.1 (side, n)

def chiasmaChoice (i : Bool × ℕ) (ω : Sample) : Chromatid := ω.2.2.2.1 i

def segregation (b : ℕ) (ω : Sample) : Chromatid := ω.2.2.2.2 b

/-- The stationary renewal epochs on both sides of the origin. The gap straddling zero
is length-biased, whereas all subsequent inter-chiasma gaps have the ordinary gamma law. -/
noncomputable def epoch (side : Bool) (n : ℕ) (ω : Sample) : ℝ :=
  if side then (1 - ω.2.1) * ω.1 + PoissonProcess.arrivalTime (gap side) n ω
  else -ω.2.1 * ω.1 - PoissonProcess.arrivalTime (gap side) n ω

/-- Chiasma indices in a chromosome window `(a, a + ℓ]`, with lengths in Morgans.
`ncard` is zero on infinite sets; finiteness is a conclusion of the wanted statement. -/
def windowIndices (a : ℝ) (ℓ : ℝ≥0) (ω : Sample) : Set (Bool × ℕ) :=
  {i | a < epoch i.1 i.2 ω ∧ epoch i.1 i.2 ω ≤ a + ℓ}

noncomputable def windowCount (a : ℝ) (ℓ : ℝ≥0) (ω : Sample) : ℕ :=
  (windowIndices a ℓ ω).ncard

noncomputable def chiasmaCount (t : ℝ≥0) (ω : Sample) : ℕ := windowCount 0 t ω

/-- The obligate variant anchors a uniform first chiasma inside the chromosome and
runs independent ordinary gamma renewals outward. The anchor occurs only once. -/
noncomputable def obligateIndices (ℓ : ℝ≥0) (ω : Sample) : Set (Option (Bool × ℕ)) :=
  {i | match i with
    | none => True
    | some (side, n) =>
      let x := if side then (ℓ : ℝ) * ω.2.1 +
          PoissonProcess.arrivalTime (gap side) (n + 1) ω
        else (ℓ : ℝ) * ω.2.1 - PoissonProcess.arrivalTime (gap side) (n + 1) ω
      0 < x ∧ x < ℓ}

noncomputable def obligateCount (ℓ : ℝ≥0) (ω : Sample) : ℕ :=
  (obligateIndices ℓ ω).ncard

/-- The expected number of chiasmata of the obligate-chiasma variant on a one-Morgan (100 cM)
bivalent, when the gaps have the gamma law with shape `v` and rate `r`. -/
noncomputable def obligateMean (v r : ℝ) : ℝ :=
  ∫ ω, (obligateCount 1 ω : ℝ) ∂modelMeasure v r

/-- The discrepancy `(2 − u)² / (0.05² + δ²)` between a simulated mean chiasma count `u`, with
simulated standard deviation `δ`, and the target of two chiasmata on a one-Morgan bivalent. -/
noncomputable def calibrationDiscrepancy (u δ : ℝ) : ℝ :=
  (2 - u) ^ 2 / ((0.05 : ℝ) ^ 2 + δ ^ 2)

noncomputable def calibrationLikelihood (u δ : ℝ) : ℝ :=
  Real.exp (-calibrationDiscrepancy u δ)

open Filter
open PoissonProcess (arrivalTime)

private abbrev GapSequence := (Bool × ℕ) → ℝ

private noncomputable def gapMeasure (v r : ℝ) : Measure GapSequence :=
  Measure.infinitePi fun _ => gammaMeasure v r

private noncomputable def fractionMeasure : Measure ℝ := volume.restrict (Icc 0 1)

private noncomputable def choiceMeasure : Measure ((Bool × ℕ) → Chromatid) :=
  Measure.infinitePi fun _ => uniformOn univ

private noncomputable def segregationMeasure : Measure (ℕ → Chromatid) :=
  Measure.infinitePi fun _ => uniformOn univ

private instance : IsProbabilityMeasure fractionMeasure where
  measure_univ := by simp [fractionMeasure, Real.volume_Icc]

private instance : IsProbabilityMeasure choiceMeasure := by
  unfold choiceMeasure
  infer_instance

private instance : IsProbabilityMeasure segregationMeasure := by
  unfold segregationMeasure
  infer_instance

private instance {v r : ℝ} [IsProbabilityMeasure (gammaMeasure v r)] :
    IsProbabilityMeasure (gapMeasure v r) := by
  unfold gapMeasure
  infer_instance

private lemma model_probability {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    IsProbabilityMeasure (modelMeasure v r) := by
  have := isProbabilityMeasure_gammaMeasure hv hr
  have := isProbabilityMeasure_gammaMeasure (show 0 < v + 1 by positivity) hr
  change IsProbabilityMeasure ((gammaMeasure (v + 1) r).prod
    (fractionMeasure.prod ((gapMeasure v r).prod (choiceMeasure.prod segregationMeasure))))
  infer_instance

private lemma gap_projection {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    MeasurePreserving (fun ω : Sample => ω.2.2.1) (modelMeasure v r) (gapMeasure v r) := by
  have := isProbabilityMeasure_gammaMeasure hv hr
  have := isProbabilityMeasure_gammaMeasure (show 0 < v + 1 by positivity) hr
  change MeasurePreserving _ ((gammaMeasure (v + 1) r).prod
    (fractionMeasure.prod ((gapMeasure v r).prod (choiceMeasure.prod segregationMeasure)))) _
  exact measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)

private lemma fraction_gap_projection {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    MeasurePreserving (fun ω : Sample => (ω.2.1, ω.2.2.1)) (modelMeasure v r)
      (fractionMeasure.prod (gapMeasure v r)) := by
  have := isProbabilityMeasure_gammaMeasure hv hr
  have := isProbabilityMeasure_gammaMeasure (show 0 < v + 1 by positivity) hr
  change MeasurePreserving _ ((gammaMeasure (v + 1) r).prod
    (fractionMeasure.prod ((gapMeasure v r).prod (choiceMeasure.prod segregationMeasure)))) _
  exact (MeasurePreserving.prod (MeasurePreserving.id _) measurePreserving_fst).comp
    measurePreserving_snd

private lemma choice_projection {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    MeasurePreserving (fun ω : Sample => ω.2.2.2.1) (modelMeasure v r) choiceMeasure := by
  have := isProbabilityMeasure_gammaMeasure hv hr
  have := isProbabilityMeasure_gammaMeasure (show 0 < v + 1 by positivity) hr
  change MeasurePreserving _ ((gammaMeasure (v + 1) r).prod
    (fractionMeasure.prod ((gapMeasure v r).prod (choiceMeasure.prod segregationMeasure)))) _
  exact measurePreserving_fst.comp
    (measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd))

private lemma segregation_projection {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    MeasurePreserving (fun ω : Sample => ω.2.2.2.2) (modelMeasure v r) segregationMeasure := by
  have := isProbabilityMeasure_gammaMeasure hv hr
  have := isProbabilityMeasure_gammaMeasure (show 0 < v + 1 by positivity) hr
  change MeasurePreserving _ ((gammaMeasure (v + 1) r).prod
    (fractionMeasure.prod ((gapMeasure v r).prod (choiceMeasure.prod segregationMeasure)))) _
  exact measurePreserving_snd.comp
    (measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd))

private lemma projected_independent {Ω ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure E} [IsProbabilityMeasure μ]
    {f : Ω → ι → E} (hf : MeasurePreserving f P (Measure.infinitePi fun _ => μ)) :
    (∀ i, HasLaw (fun ω => f ω i) μ P) ∧ iIndepFun (fun i ω => f ω i) P := by
  have hl (i : ι) : HasLaw (fun ω => f ω i) μ P :=
    ((measurePreserving_eval_infinitePi (fun _ => μ) i).comp hf).hasLaw
  exact ⟨hl, (iIndepFun_iff_hasLaw_Pi_infinitePi hl hf.aemeasurable).mpr hf.hasLaw⟩

private lemma gap_laws {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    (∀ i : Bool × ℕ, HasLaw (gap i.1 i.2) (gammaMeasure v r) (modelMeasure v r)) ∧
    iIndepFun (fun i : Bool × ℕ => gap i.1 i.2) (modelMeasure v r) := by
  have := model_probability hv hr
  have := isProbabilityMeasure_gammaMeasure hv hr
  exact projected_independent (gap_projection hv hr)

@[fun_prop]
private lemma measurable_gap (side : Bool) (n : ℕ) : Measurable (gap side n) :=
  (measurable_pi_apply (side, n)).comp (by fun_prop)

@[fun_prop]
private lemma measurable_arrival {Ω : Type*} [MeasurableSpace Ω] {T : ℕ → Ω → ℝ}
    (hT : ∀ n, Measurable (T n)) (n : ℕ) : Measurable (arrivalTime T n) :=
  Finset.measurable_sum _ fun i _ => hT i

@[fun_prop]
private lemma measurable_epoch (i : Bool × ℕ) : Measurable (epoch i.1 i.2) := by
  unfold epoch
  split <;> fun_prop

private lemma measurable_windowCount (a : ℝ) (ℓ : ℝ≥0) : Measurable (windowCount a ℓ) := by
  refine measurable_ncard.comp (Measurable.of_mem fun i => ?_)
  exact measurableSet_setOfPred.mp ((measurableSet_lt measurable_const
    (measurable_epoch i)).inter (measurableSet_le (measurable_epoch i) measurable_const))

private lemma lintegral_encard {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} {S : Ω → Set ι} (hS : ∀ i, MeasurableSet {ω | i ∈ S ω}) :
    (∫⁻ ω, (S ω).encard.toENNReal ∂P) = ∑' i, P {ω | i ∈ S ω} := by
  classical
  let F (i : ι) := ({ω | i ∈ S ω} : Set Ω).indicator (fun _ => (1 : ℝ≥0∞))
  have heq (ω : Ω) : (S ω).encard.toENNReal = ∑' i, F i ω := by
    rw [← ENNReal.tsum_set_one, tsum_subtype (S ω) (fun _ => (1 : ℝ≥0∞))]
    refine tsum_congr fun i => ?_
    by_cases hi : i ∈ S ω <;> simp [F, hi]
  simp_rw [heq]
  rw [lintegral_tsum (f := F) (fun i =>
    (measurable_const.indicator (hS i)).aemeasurable)]
  refine tsum_congr fun i => ?_
  exact (lintegral_indicator_const (hS i) _).trans (one_mul _)

private lemma encard_lt_top_ae {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} {S : Ω → Set ι} (hS : ∀ i, MeasurableSet {ω | i ∈ S ω})
    (h : (∫⁻ ω, (S ω).encard.toENNReal ∂P) < ∞) : ∀ᵐ ω ∂P, (S ω).Finite := by
  have hm : Measurable fun ω => (S ω).encard.toENNReal :=
    (Measurable.of_discrete (f := ENat.toENNReal)).comp
      (measurable_encard.comp (Measurable.of_mem fun i => measurableSet_setOfPred.mp (hS i)))
  filter_upwards [ae_lt_top hm h.ne] with ω hω
  exact Set.encard_ne_top_iff.mp (fun he => hω.ne (by simp [he]))

private lemma gamma_arrival_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ → Ω → ℝ} {v r : ℝ} (hv : 0 < v) (hr : 0 < r)
    (hm : ∀ n, Measurable (T n)) (hl : ∀ n, HasLaw (T n) (gammaMeasure v r) P)
    (hi : iIndepFun T P) (b : ℝ) (n : ℕ) :
    P {ω | arrivalTime T n ω ≤ b} ≤
      ENNReal.ofReal (Real.exp b) * ENNReal.ofReal ((r / (r + 1)) ^ v) ^ n := by
  classical
  let f (i : ℕ) (ω : Ω) := ENNReal.ofReal (Real.exp (-T i ω))
  have hf (i : ℕ) : Measurable (f i) := by
    exact (Real.continuous_exp.measurable.comp (hm i).neg).ennreal_ofReal
  have hif : iIndepFun f P :=
    hi.comp (fun _ x => ENNReal.ofReal (Real.exp (-x))) (fun _ => by fun_prop)
  have hmean (i : ℕ) : (∫⁻ ω, f i ω ∂P) = ENNReal.ofReal ((r / (r + 1)) ^ v) := by
    change (∫⁻ ω, ENNReal.ofReal (Real.exp (-T i ω)) ∂P) = _
    rw [(hl i).lintegral_comp (f := fun x => ENNReal.ofReal (Real.exp (-x))) (by fun_prop)]
    have hInt : Integrable (fun x : ℝ => Real.exp (-x)) (gammaMeasure v r) := by
      simpa only [neg_one_mul] using
        (integrable_exp_mul_gammaMeasure (t := -1) hv hr (by linarith))
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => Real.exp_nonneg _)]
    congr 1
    simpa only [mgf, id_eq, neg_one_mul, sub_neg_eq_add] using
      (mgf_gammaMeasure_of_lt (t := -1) hv hr (by linarith))
  let A := {ω : Ω | arrivalTime T n ω ≤ b}
  have hA : MeasurableSet A := measurableSet_le (measurable_arrival hm n) measurable_const
  calc
    P A = ∫⁻ ω, A.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
      rw [lintegral_indicator_const hA, one_mul]
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp b) * ∏ i ∈ Finset.range n, f i ω ∂P := by
      apply lintegral_mono
      intro ω
      by_cases hω : ω ∈ A
      · have hle : arrivalTime T n ω ≤ b := hω
        simp only [indicator_of_mem hω]
        rw [show (∏ i ∈ Finset.range n, f i ω) =
            ENNReal.ofReal (Real.exp (-arrivalTime T n ω)) by
          simp only [f, arrivalTime]
          rw [← Finset.sum_neg_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
          exact fun _ _ => Real.exp_nonneg _,
          ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
          ← ENNReal.ofReal_one, ← Real.exp_zero]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
      · simp [hω]
    _ = _ := by
      rw [lintegral_const_mul _ (Finset.measurable_prod _ fun i _ => hf i),
        lintegral_prod_eq_prod_lintegral_of_indepFun _ f hif hf]
      simp [hmean]

private lemma bounded_arrivals {v r : ℝ} (hv : 0 < v) (hr : 0 < r) (b : ℝ) :
    let S := fun ω : Sample => {i : Bool × ℕ | arrivalTime (gap i.1) i.2 ω ≤ b}
    (∫⁻ ω, (S ω).encard.toENNReal ∂modelMeasure v r) < ∞ := by
  dsimp
  rw [lintegral_encard (fun i => measurableSet_le (measurable_arrival
    (measurable_gap i.1) i.2) measurable_const)]
  let q := ENNReal.ofReal ((r / (r + 1)) ^ v)
  have hq : q < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.2
      (Real.rpow_lt_one (by positivity) ((div_lt_one (by positivity)).mpr (by linarith)) hv)
  have hg := gap_laws hv hr
  calc
    _ ≤ ∑' i : Bool × ℕ, ENNReal.ofReal (Real.exp b) * q ^ i.2 :=
      tsum_le_tsum fun i => gamma_arrival_bound hv hr (measurable_gap i.1)
        (fun n => hg.1 (i.1, n)) (hg.2.precomp (g := fun n : ℕ => (i.1, n))
          (fun _ _ h => congrArg Prod.snd h)) b i.2
    _ < ∞ := by
      rw [tsum_prod', tsum_fintype]
      apply ENNReal.sum_lt_top.mpr
      intro i _
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hq))

private lemma ae_bounded_arrivals {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    ∀ᵐ ω ∂modelMeasure v r, ∀ b : ℝ,
      {i : Bool × ℕ | arrivalTime (gap i.1) i.2 ω ≤ b}.Finite := by
  have h (m : ℕ) := encard_lt_top_ae (S := fun ω : Sample =>
    {i : Bool × ℕ | arrivalTime (gap i.1) i.2 ω ≤ (m : ℝ)})
    (fun i => measurableSet_le (measurable_arrival (measurable_gap i.1) i.2) measurable_const)
    (bounded_arrivals hv hr m)
  filter_upwards [ae_all_iff.mpr h] with ω hω
  intro b
  obtain ⟨m, hm⟩ := exists_nat_ge b
  exact (hω m).subset fun i hi => (show arrivalTime (gap i.1) i.2 ω ≤ b from hi).trans hm

private lemma ae_model_coordinates {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    ∀ᵐ ω ∂modelMeasure v r, 0 ≤ ω.1 ∧ ω.2.1 ∈ Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_gammaMeasure hv hr
  let P := modelMeasure v r
  have h₁ : MeasurePreserving (Prod.fst : Sample → ℝ) P (gammaMeasure (v + 1) r) := by
    change MeasurePreserving _ ((gammaMeasure (v + 1) r).prod
      (fractionMeasure.prod ((gapMeasure v r).prod (choiceMeasure.prod segregationMeasure)))) _
    exact measurePreserving_fst
  have h₂ := measurePreserving_fst.comp (fraction_gap_projection hv hr)
  have h₁' := (h₁.hasLaw.ae_iff measurableSet_Ici.mem).2 (ae_nonneg_gammaMeasure (v + 1) r)
  have h₂' := (h₂.hasLaw.ae_iff measurableSet_Icc.mem).2
    (ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1)))
  exact h₁'.and h₂'

private lemma window_subset_arrivals (a : ℝ) (ℓ : ℝ≥0) {ω : Sample}
    (hω : 0 ≤ ω.1 ∧ ω.2.1 ∈ Icc (0 : ℝ) 1) :
    windowIndices a ℓ ω ⊆ {i : Bool × ℕ |
      arrivalTime (gap i.1) i.2 ω ≤ max (-a) (a + ℓ)} := by
  rintro ⟨side, n⟩ ⟨hl, hu⟩
  change arrivalTime (gap side) n ω ≤ max (-a) (a + ℓ)
  cases side
  · apply le_max_of_le_left
    simp only [epoch, Bool.false_eq_true, ite_false] at hl
    nlinarith [mul_nonneg hω.2.1 hω.1]
  · apply le_max_of_le_right
    simp only [epoch, ite_true] at hu
    nlinarith [mul_nonneg (sub_nonneg.mpr hω.2.2) hω.1]

private lemma window_finite_integrable {v r : ℝ} (hv : 0 < v) (hr : 0 < r)
    (a : ℝ) (ℓ : ℝ≥0) :
    (∀ᵐ ω ∂modelMeasure v r, (windowIndices a ℓ ω).Finite) ∧
    Integrable (fun ω => (windowCount a ℓ ω : ℝ)) (modelMeasure v r) := by
  have hfinite : ∀ᵐ ω ∂modelMeasure v r, (windowIndices a ℓ ω).Finite := by
    filter_upwards [ae_bounded_arrivals hv hr, ae_model_coordinates hv hr] with ω hf hω
    exact (hf _).subset (window_subset_arrivals a ℓ hω)
  refine ⟨hfinite, (measurable_from_nat.comp (measurable_windowCount a ℓ)).aestronglyMeasurable,
    ?_⟩
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (bounded_arrivals hv hr (max (-a) (a + ℓ)))
  filter_upwards [hfinite, ae_model_coordinates hv hr] with ω hf hω
  have h := Set.encard_mono (window_subset_arrivals a ℓ hω)
  simpa [windowCount, ← hf.cast_ncard_eq] using ENat.toENNReal_mono h

private lemma chiasma_monotone {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    ∀ᵐ ω ∂modelMeasure v r, Monotone fun t => chiasmaCount t ω := by
  filter_upwards [ae_bounded_arrivals hv hr, ae_model_coordinates hv hr] with ω hf hω
  intro s t hst
  exact Set.ncard_le_ncard
    (fun _ hi => ⟨hi.1, hi.2.trans (add_le_add_right (NNReal.coe_le_coe.mpr hst) 0)⟩)
    ((hf _).subset (window_subset_arrivals 0 t hω))

private lemma obligate_finite {v r : ℝ} (hv : 0 < v) (hr : 0 < r) (ℓ : ℝ≥0) :
    ∀ᵐ ω ∂modelMeasure v r, (obligateIndices ℓ ω).Finite ∧ 1 ≤ obligateCount ℓ ω := by
  filter_upwards [ae_bounded_arrivals hv hr, ae_model_coordinates hv hr] with ω hf hω
  let f (i : Bool × ℕ) := (i.1, i.2 + 1)
  have hinj : Function.Injective f := by
    rintro ⟨b, n⟩ ⟨c, m⟩ h
    simpa [f] using h
  have hsub : obligateIndices ℓ ω ⊆ insert none
      (some '' (f ⁻¹' {i : Bool × ℕ | arrivalTime (gap i.1) i.2 ω ≤ (ℓ : ℝ)})) := by
    rintro (_ | ⟨side, n⟩) hi
    · exact mem_insert _ _
    · apply mem_insert_of_mem
      refine ⟨(side, n), ?_, rfl⟩
      change arrivalTime (gap side) (n + 1) ω ≤ (ℓ : ℝ)
      have hu : 0 ≤ (ℓ : ℝ) * ω.2.1 := mul_nonneg ℓ.coe_nonneg hω.2.1
      have hu' : (ℓ : ℝ) * ω.2.1 ≤ ℓ := mul_le_of_le_one_right ℓ.coe_nonneg hω.2.2
      cases side
      · change 0 < (ℓ : ℝ) * ω.2.1 - arrivalTime (gap false) (n + 1) ω ∧ _ at hi
        linarith [hi.1]
      · change _ ∧ (ℓ : ℝ) * ω.2.1 + arrivalTime (gap true) (n + 1) ω < ℓ at hi
        linarith [hi.2]
  have hfin := ((((hf ℓ).preimage hinj.injOn).image some).insert none).subset hsub
  exact ⟨hfin, Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem
    (show none ∈ obligateIndices ℓ ω from trivial) hfin)⟩

private abbrev GapIndex := Option (Bool × ℕ)

private abbrev PalmGaps := GapIndex → ℝ

private noncomputable def palmMeasure (v r : ℝ) : Measure PalmGaps :=
  Measure.infinitePi fun _ => gammaMeasure v r

private instance {v r : ℝ} [IsProbabilityMeasure (gammaMeasure v r)] :
    IsProbabilityMeasure (palmMeasure v r) := by
  unfold palmMeasure
  infer_instance

private def unpackGaps (g : PalmGaps) : ℝ × GapSequence := (g none, fun i => g (some i))

@[fun_prop]
private lemma measurable_unpackGaps : Measurable unpackGaps := by
  unfold unpackGaps
  fun_prop

private lemma unpack_preserving {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    MeasurePreserving unpackGaps (palmMeasure v r) ((gammaMeasure v r).prod (gapMeasure v r)) := by
  have := isProbabilityMeasure_gammaMeasure hv hr
  refine ⟨measurable_unpackGaps, ?_⟩
  let S : Set GapIndex := {none}
  let T : Set GapIndex := range some
  have hST : Disjoint S T := by simp [S, T]
  have hi : iIndepFun (fun (i : GapIndex) (g : PalmGaps) => g i) (palmMeasure v r) :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  let j : S := ⟨none, by simp [S]⟩
  let k (i : Bool × ℕ) : T := ⟨some i, mem_range_self i⟩
  have hind : IndepFun (fun g : PalmGaps => g none) (fun g i => g (some i)) (palmMeasure v r) :=
    (hi.indepFun_set S T hST (fun _ => measurable_pi_apply _)).comp
      (measurable_pi_apply j) (measurable_pi_iff.mpr fun i => measurable_pi_apply (k i))
  change (palmMeasure v r).map (fun g => (g none, fun i => g (some i))) = _
  rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply _).aemeasurable]
  exact congrArg₂ Measure.prod (Measure.infinitePi_map_eval _ _)
    (Measure.map_infinitePi_infinitePi_of_inj (Option.some_injective _))

-- Move the distinguished renewal point one step to the right.
private def nextPoint : (Bool × ℕ) ≃ (Bool × ℕ) where
  toFun
    | (false, 0) => (true, 0)
    | (false, n + 1) => (false, n)
    | (true, n) => (true, n + 1)
  invFun
    | (true, 0) => (false, 0)
    | (true, n + 1) => (true, n)
    | (false, n) => (false, n + 1)
  left_inv := by rintro ⟨(_ | _), (_ | n)⟩ <;> rfl
  right_inv := by rintro ⟨(_ | _), (_ | n)⟩ <;> rfl

private def nextGap : GapIndex ≃ GapIndex where
  toFun
    | none => some (true, 0)
    | some (false, 0) => none
    | some (false, n + 1) => some (false, n)
    | some (true, n) => some (true, n + 1)
  invFun
    | none => some (false, 0)
    | some (true, 0) => none
    | some (true, n + 1) => some (true, n)
    | some (false, n) => some (false, n + 1)
  left_inv := by rintro (_ | ⟨(_ | _), (_ | n)⟩) <;> rfl
  right_inv := by rintro (_ | ⟨(_ | _), (_ | n)⟩) <;> rfl

private def shiftGaps (g : PalmGaps) : PalmGaps := fun i => g (nextGap i)

private lemma shift_preserving {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    MeasurePreserving shiftGaps (palmMeasure v r) (palmMeasure v r) := by
  have := isProbabilityMeasure_gammaMeasure hv hr
  exact ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _,
    Measure.map_infinitePi_infinitePi_of_inj nextGap.injective⟩

private noncomputable def palmEpoch (g : ℝ × GapSequence) (i : Bool × ℕ) : ℝ :=
  if i.1 then g.1 + ∑ n ∈ Finset.range i.2, g.2 (true, n)
  else -(∑ n ∈ Finset.range i.2, g.2 (false, n))

@[fun_prop]
private lemma measurable_palmEpoch (i : Bool × ℕ) : Measurable (fun g => palmEpoch g i) := by
  unfold palmEpoch
  split <;> fun_prop

private lemma palmEpoch_shift (g : PalmGaps) (i : Bool × ℕ) :
    palmEpoch (unpackGaps (shiftGaps g)) i + g none =
      palmEpoch (unpackGaps g) (nextPoint i) := by
  rcases i with ⟨(_ | _), n⟩
  · cases n with
    | zero => simp [palmEpoch, unpackGaps, nextPoint]
    | succ n =>
      simp only [palmEpoch, unpackGaps, nextPoint, Equiv.coe_fn_mk, Bool.false_eq_true, ite_false]
      rw [Finset.sum_range_succ']
      change -(∑ j ∈ Finset.range n, g (some (false, j)) + g none) + g none = _
      ring
  · simp only [palmEpoch, unpackGaps, nextPoint, Equiv.coe_fn_mk, ite_true]
    rw [Finset.sum_range_succ']
    change g (some (true, 0)) + (∑ j ∈ Finset.range n, g (some (true, j + 1))) + g none = _
    ring

private noncomputable def palmWindow (a : ℝ) (ℓ : ℝ≥0) (z : (ℝ × GapSequence) × ℝ) : ℕ :=
  {i : Bool × ℕ | z.2 + a < palmEpoch z.1 i ∧ palmEpoch z.1 i ≤ z.2 + a + ℓ}.ncard

@[fun_prop]
private lemma measurable_palmWindow (a : ℝ) (ℓ : ℝ≥0) : Measurable (palmWindow a ℓ) := by
  refine measurable_ncard.comp (Measurable.of_mem fun i => measurableSet_setOfPred.mp ?_)
  exact (measurableSet_lt (by fun_prop) ((measurable_palmEpoch i).comp measurable_fst)).inter
    (measurableSet_le ((measurable_palmEpoch i).comp measurable_fst) (by fun_prop))

private lemma palmWindow_shift (g : PalmGaps) (x a : ℝ) (ℓ : ℝ≥0) :
    palmWindow a ℓ (unpackGaps (shiftGaps g), x) =
      palmWindow a ℓ (unpackGaps g, g none + x) := by
  unfold palmWindow
  refine (Set.ncard_image_of_injective _ nextPoint.injective).symm.trans ?_
  apply congrArg Set.ncard
  ext i
  obtain ⟨j, rfl⟩ := nextPoint.surjective i
  rw [Set.mem_image_equiv, Equiv.symm_apply_apply]
  simp only [Set.mem_ofPred_eq, ← palmEpoch_shift]
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma palmWindow_model (a : ℝ) (ℓ : ℝ≥0) (ω : Sample) :
    palmWindow a ℓ ((ω.1, ω.2.2.1), ω.1 * ω.2.1) = windowCount a ℓ ω := by
  unfold palmWindow windowCount
  congr 1
  ext ⟨side, n⟩
  cases side <;>
    simp only [palmEpoch, windowIndices, epoch, arrivalTime, gap, Set.mem_ofPred_eq,
      Bool.false_eq_true, ite_false, ite_true] <;>
    constructor <;> intro h <;> exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩

private lemma measurable_interval_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω × ℝ → ℝ≥0∞} (hf : Measurable f) {a b : Ω → ℝ}
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun g => ∫⁻ x in Ioc (a g) (b g), f (g, x)) := by
  let S := {z : Ω × ℝ | a z.1 < z.2 ∧ z.2 ≤ b z.1}
  have hS : MeasurableSet S :=
    (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))
  convert (hf.indicator hS).lintegral_prod_right' (ν := (volume : Measure ℝ)) using 1
  ext g
  rw [← lintegral_indicator measurableSet_Ioc]
  rfl

private lemma lintegral_Ioc_translate {f : ℝ → ℝ≥0∞} (hf : Measurable f) (a b c : ℝ) :
    (∫⁻ x in Ioc a b, f (c + x)) = ∫⁻ x in Ioc (c + a) (c + b), f x := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) c).setLIntegral_comp_preimage
    (s := Ioc (c + a) (c + b)) measurableSet_Ioc hf
  convert h using 2
  ext x
  simp

private lemma lintegral_Ioc_split (f : ℝ → ℝ≥0∞) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (∫⁻ x in Ioc a b, f x) + (∫⁻ x in Ioc b c, f x) = ∫⁻ x in Ioc a c, f x := by
  rw [← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
    Ioc_union_Ioc_eq_Ioc hab hbc]

-- The two extra integrals at the ends of the translated interval have the same expectation.
private lemma palm_stationary {v r : ℝ} (hv : 0 < v) (hr : 0 < r)
    {f : PalmGaps × ℝ → ℝ≥0∞} (hf : Measurable f) (hbound : ∀ z, f z ≤ 1)
    (hshift : ∀ g x, f (shiftGaps g, x) = f (g, g none + x))
    {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ g, (∫⁻ x in Ioc 0 (g none), f (g, a + x)) ∂palmMeasure v r) =
      ∫⁻ g, (∫⁻ x in Ioc 0 (g none), f (g, x)) ∂palmMeasure v r := by
  have := isProbabilityMeasure_gammaMeasure hv hr
  let Q := palmMeasure v r
  let A (g : PalmGaps) := ∫⁻ x in Ioc 0 (g none), f (g, a + x)
  let B (g : PalmGaps) := ∫⁻ x in Ioc 0 (g none), f (g, x)
  let C (g : PalmGaps) := ∫⁻ x in Ioc 0 a, f (g, x)
  let D (g : PalmGaps) := ∫⁻ x in Ioc 0 a, f (g, g none + x)
  have hA : Measurable A := measurable_interval_lintegral (f := fun z => f (z.1, a + z.2))
    (by fun_prop) measurable_const (measurable_pi_apply _)
  have hB : Measurable B := measurable_interval_lintegral hf
    measurable_const (measurable_pi_apply _)
  have hC : Measurable C := measurable_interval_lintegral hf measurable_const measurable_const
  have hCD : (∫⁻ g, D g ∂Q) = ∫⁻ g, C g ∂Q := by
    have h := (shift_preserving hv hr).lintegral_comp hC
    simpa only [C, D, hshift] using h
  have hCfin : (∫⁻ g, C g ∂Q) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal a) ENNReal.ofReal_ne_top ?_
    calc
      _ ≤ ∫⁻ _ : PalmGaps, (∫⁻ _ in Ioc (0 : ℝ) a, (1 : ℝ≥0∞)) ∂Q :=
        lintegral_mono fun _ => lintegral_mono fun _ => hbound _
      _ = _ := by simp [Q, Real.volume_Ioc]
  have hnonneg : ∀ᵐ g ∂Q, 0 ≤ g none :=
    ((measurePreserving_eval_infinitePi (fun _ : GapIndex => gammaMeasure v r)
      none).hasLaw.ae_iff measurableSet_Ici.mem).mpr (ae_nonneg_gammaMeasure v r)
  have heq : (fun g => A g + C g) =ᵐ[Q] fun g => B g + D g := by
    filter_upwards [hnonneg] with g hg
    have hm : Measurable (fun x => f (g, x)) := by fun_prop
    dsimp [A, B, C, D]
    rw [lintegral_Ioc_translate hm, lintegral_Ioc_translate hm, add_zero, add_zero,
      add_comm a (g none), add_comm (∫⁻ x in Ioc a (g none + a), f (g, x)),
      lintegral_Ioc_split _ ha (le_add_of_nonneg_left hg),
      lintegral_Ioc_split _ hg (le_add_of_nonneg_right ha)]
  have h := lintegral_congr_ae heq
  rw [lintegral_add_left hA C, lintegral_add_left hB D, hCD] at h
  exact ENNReal.add_left_inj hCfin |>.mp h

private lemma lintegral_fraction_scale {f : ℝ → ℝ≥0∞} (hf : Measurable f) {x : ℝ}
    (hx : 0 < x) :
    ENNReal.ofReal x * (∫⁻ u, f (x * u) ∂fractionMeasure) = ∫⁻ t in Ioc 0 x, f t := by
  have hpre : (x * ·) ⁻¹' Ioc 0 x = Ioc (0 : ℝ) 1 := by
    rw [preimage_const_mul_Ioc₀ 0 x hx, zero_div, div_self hx.ne']
  have h := setLIntegral_map (μ := (volume : Measure ℝ)) (s := Ioc 0 x)
    measurableSet_Ioc hf (measurable_const_mul x)
  rw [Real.map_volume_mul_left hx.ne', Measure.restrict_smul, lintegral_smul_measure,
    smul_eq_mul, hpre,
    restrict_Ioc_eq_restrict_Icc (μ := volume) (a := (0 : ℝ)) (b := 1)] at h
  change _ * (∫⁻ u, f (x * u) ∂volume.restrict (Icc 0 1)) = _
  rw [← h, ← mul_assoc, abs_of_pos (inv_pos.mpr hx),
    ← ENNReal.ofReal_mul hx.le, mul_inv_cancel₀ hx.ne', ENNReal.ofReal_one, one_mul]

private lemma gammaPDF_length_bias {v r x : ℝ} (hv : 0 < v) (hr : 0 < r) (hx : 0 < x) :
    gammaPDF (v + 1) r x = ENNReal.ofReal (r / v) * gammaPDF v r x * ENNReal.ofReal x := by
  rw [gammaPDF, gammaPDF,
    ← ENNReal.ofReal_mul (show 0 ≤ r / v by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (gammaPDFReal_nonneg hv hr x))]
  congr 1
  simp only [gammaPDFReal, ite_eq_left hx.le, add_sub_cancel_right,
    Real.rpow_add hr, Real.rpow_one, Real.Gamma_add_one hv.ne']
  rw [show x ^ v = x ^ (v - 1) * x by
    calc
      x ^ v = x ^ (v - 1) * x ^ (1 : ℝ) := by rw [← Real.rpow_add hx]; ring_nf
      _ = _ := by rw [Real.rpow_one]]
  field_simp [(Real.Gamma_pos_of_pos hv).ne']

private lemma model_gap_fraction {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    MeasurePreserving (fun ω : Sample => ((ω.1, ω.2.2.1), ω.2.1)) (modelMeasure v r)
      (((gammaMeasure (v + 1) r).prod (gapMeasure v r)).prod fractionMeasure) := by
  have := isProbabilityMeasure_gammaMeasure hv hr
  have := isProbabilityMeasure_gammaMeasure (show 0 < v + 1 by positivity) hr
  let μ := gammaMeasure (v + 1) r
  let ν := gapMeasure v r
  let U := fractionMeasure
  change MeasurePreserving _ (μ.prod (U.prod (ν.prod
    (choiceMeasure.prod segregationMeasure)))) ((μ.prod ν).prod U)
  exact ((measurePreserving_prodAssoc μ ν U).symm MeasurableEquiv.prodAssoc).comp
    ((MeasurePreserving.id μ).prod
      ((Measure.measurePreserving_swap (μ := U) (ν := ν)).comp
        ((MeasurePreserving.id U).prod measurePreserving_fst)))

private lemma model_palm_lintegral {v r : ℝ} (hv : 0 < v) (hr : 0 < r)
    {f : (ℝ × GapSequence) × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f ((ω.1, ω.2.2.1), ω.1 * ω.2.1) ∂modelMeasure v r) =
      ENNReal.ofReal (r / v) *
        ∫⁻ g, (∫⁻ t in Ioc 0 (g none), f (unpackGaps g, t)) ∂palmMeasure v r := by
  have := isProbabilityMeasure_gammaMeasure hv hr
  have := isProbabilityMeasure_gammaMeasure (show 0 < v + 1 by positivity) hr
  let A (z : (ℝ × GapSequence) × ℝ) := f (z.1, z.1.1 * z.2)
  let B (g : ℝ × GapSequence) := ∫⁻ t in Ioc 0 g.1, f (g, t)
  have hA : Measurable A := by dsimp [A]; fun_prop
  have hB : Measurable B := measurable_interval_lintegral hf measurable_const measurable_fst
  change (∫⁻ ω, A ((ω.1, ω.2.2.1), ω.2.1) ∂modelMeasure v r) =
    ENNReal.ofReal (r / v) * ∫⁻ g, B (unpackGaps g) ∂palmMeasure v r
  let C (z : ℝ × GapSequence) := ENNReal.ofReal (r / v) * B z
  have hC : Measurable C := measurable_const.mul hB
  rw [(model_gap_fraction hv hr).lintegral_comp hA, (unpack_preserving hv hr).lintegral_comp hB,
    lintegral_prod A hA.aemeasurable, lintegral_prod _ hA.lintegral_prod_right'.aemeasurable,
    ← lintegral_const_mul _ hB]
  change _ = ∫⁻ z, C z ∂(gammaMeasure v r).prod (gapMeasure v r)
  rw [lintegral_prod C hC.aemeasurable]
  simp only [gammaMeasure]
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaPDF _ _)
    hA.lintegral_prod_right'.lintegral_prod_right',
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaPDF _ _) hC.lintegral_prod_right']
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply]
  by_cases hx : 0 < x
  · have hAy : Measurable (fun y => ∫⁻ u, A ((x, y), u) ∂fractionMeasure) :=
      (hA.lintegral_prod_right' (ν := fractionMeasure)).comp measurable_prodMk_left
    have hCy : Measurable (fun y => C (x, y)) := hC.comp measurable_prodMk_left
    rw [gammaPDF_length_bias hv hr hx, ← lintegral_const_mul _ hAy, ← lintegral_const_mul _ hCy]
    apply lintegral_congr
    intro y
    change _ * (∫⁻ u, f ((x, y), x * u) ∂fractionMeasure) =
      gammaPDF v r x * (ENNReal.ofReal (r / v) * ∫⁻ t in Ioc 0 x, f ((x, y), t))
    rw [mul_assoc, lintegral_fraction_scale (f := fun t => f ((x, y), t))
      (by fun_prop) hx]
    ac_rfl
  · have hzero : gammaPDF (v + 1) r x = 0 := by
      rcases (le_of_not_gt hx).eq_or_lt with he | hlt
      · subst x
        simp [gammaPDF_of_nonneg (le_refl (0 : ℝ)), Real.zero_rpow hv.ne']
      · exact gammaPDF_of_neg hlt
    simp [hzero, C, B, Ioc_eq_empty hx]

private lemma window_stationary_nonneg {v r : ℝ} (hv : 0 < v) (hr : 0 < r)
    {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (s : Fin n → ℝ) (ℓ : Fin n → ℝ≥0) :
    (modelMeasure v r).map (fun ω i => windowCount (a + s i) (ℓ i) ω) =
      (modelMeasure v r).map (fun ω i => windowCount (s i) (ℓ i) ω) := by
  ext E hE
  let F (z : (ℝ × GapSequence) × ℝ) : Fin n → ℕ :=
    fun i => palmWindow (s i) (ℓ i) z
  classical
  let f (z : (ℝ × GapSequence) × ℝ) := E.indicator (fun _ => (1 : ℝ≥0∞)) (F z)
  have hf : Measurable f := (measurable_const.indicator hE).comp
    (measurable_pi_iff.mpr fun i => measurable_palmWindow (s i) (ℓ i))
  have hleft : Measurable (fun ω i => windowCount (a + s i) (ℓ i) ω) :=
    measurable_pi_iff.mpr fun i => measurable_windowCount _ _
  have hright : Measurable (fun ω i => windowCount (s i) (ℓ i) ω) :=
    measurable_pi_iff.mpr fun i => measurable_windowCount _ _
  have htrans (z : (ℝ × GapSequence) × ℝ) (i : Fin n) :
      palmWindow (s i) (ℓ i) (z.1, a + z.2) = palmWindow (a + s i) (ℓ i) z := by
    unfold palmWindow
    rw [show a + z.2 + s i = z.2 + (a + s i) by ring]
  have hl (ω : Sample) : f ((ω.1, ω.2.2.1), a + ω.1 * ω.2.1) =
      ((fun ω i => windowCount (a + s i) (ℓ i) ω) ⁻¹' E).indicator
        (fun _ => (1 : ℝ≥0∞)) ω := by
    have hF : F ((ω.1, ω.2.2.1), a + ω.1 * ω.2.1) =
        fun i => windowCount (a + s i) (ℓ i) ω :=
      funext fun i => (htrans ((ω.1, ω.2.2.1), ω.1 * ω.2.1) i).trans (palmWindow_model _ _ ω)
    change E.indicator _ (F _) = _
    rw [hF]
    rfl
  have hh (ω : Sample) : f ((ω.1, ω.2.2.1), ω.1 * ω.2.1) =
      ((fun ω i => windowCount (s i) (ℓ i) ω) ⁻¹' E).indicator
        (fun _ => (1 : ℝ≥0∞)) ω := by
    have hF : F ((ω.1, ω.2.2.1), ω.1 * ω.2.1) = fun i => windowCount (s i) (ℓ i) ω :=
      funext fun i => palmWindow_model _ _ ω
    change E.indicator _ (F _) = _
    rw [hF]
    rfl
  have hpal := palm_stationary hv hr (f := fun z => f (unpackGaps z.1, z.2))
    (by fun_prop) (fun z => by
      change E.indicator (fun _ => (1 : ℝ≥0∞)) (F _) ≤ 1
      by_cases hz : F (unpackGaps z.1, z.2) ∈ E <;> simp [hz])
    (fun g x => by
      change E.indicator _ (F _) = E.indicator _ (F _)
      exact congrArg (E.indicator (fun _ => (1 : ℝ≥0∞)))
        (funext fun i => palmWindow_shift g x (s i) (ℓ i))) ha
  have hL := model_palm_lintegral hv hr (f := fun z => f (z.1, a + z.2)) (by fun_prop)
  have hR := model_palm_lintegral hv hr hf
  simp_rw [hl] at hL
  simp_rw [hh] at hR
  rw [Measure.map_apply hleft hE, Measure.map_apply hright hE]
  calc
    _ = (∫⁻ ω, ((fun ω i => windowCount (a + s i) (ℓ i) ω) ⁻¹' E).indicator
        (fun _ => (1 : ℝ≥0∞)) ω ∂modelMeasure v r) := by
      rw [lintegral_indicator_const (hleft hE), one_mul]
    _ = _ := by
      rw [hL, hpal, ← hR, lintegral_indicator_const (hright hE), one_mul]

private lemma window_stationary {v r : ℝ} (hv : 0 < v) (hr : 0 < r)
    (a : ℝ) (n : ℕ) (s : Fin n → ℝ) (ℓ : Fin n → ℝ≥0) :
    (modelMeasure v r).map (fun ω i => windowCount (a + s i) (ℓ i) ω) =
      (modelMeasure v r).map (fun ω i => windowCount (s i) (ℓ i) ω) := by
  rcases le_total 0 a with ha | ha
  · exact window_stationary_nonneg hv hr ha n s ℓ
  · have h := window_stationary_nonneg hv hr (neg_nonneg.mpr ha) n (fun i => a + s i) ℓ
    simpa only [← add_assoc, neg_add_cancel, zero_add] using h.symm

private def ordinaryGap (side : Bool) (n : ℕ) (g : GapSequence) : ℝ := g (side, n)

@[fun_prop]
private lemma measurable_ordinaryGap (side : Bool) (n : ℕ) :
    Measurable (ordinaryGap side n) :=
  measurable_pi_apply (side, n)

private lemma exponential_gap_laws (side : Bool) :
    (∀ n, HasLaw (ordinaryGap side n) (expMeasure (2 : ℝ)) (gapMeasure 1 2)) ∧
    iIndepFun (ordinaryGap side) (gapMeasure 1 2) := by
  have := isProbabilityMeasure_gammaMeasure (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 2)
  have h := projected_independent
    (MeasurePreserving.id (gapMeasure 1 2) :
      MeasurePreserving (id : GapSequence → GapSequence) (gapMeasure 1 2)
        (Measure.infinitePi fun _ : Bool × ℕ => gammaMeasure 1 2))
  exact ⟨fun n => h.1 (side, n), h.2.precomp (g := fun n : ℕ => (side, n))
    (fun _ _ heq => congrArg Prod.snd heq)⟩

private lemma ae_finite_exp_arrivals (side : Bool) (t : ℝ≥0) :
    ∀ᵐ g ∂gapMeasure 1 2, {n : ℕ | arrivalTime (ordinaryGap side) (n + 1) g ≤ t}.Finite := by
  have hl := exponential_gap_laws side
  have hm (n : ℕ) := measurableSet_le (measurable_arrival (measurable_ordinaryGap side)
    (n + 1)) (measurable_const (a := (t : ℝ)))
  apply encard_lt_top_ae hm
  rw [lintegral_encard hm]
  calc
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp t) *
        (ENNReal.ofReal ((2 : ℝ) / (2 + 1))) ^ (n + 1) := by
      apply tsum_le_tsum
      intro n
      simpa only [Set.mem_ofPred_eq, Real.rpow_one] using
        gamma_arrival_bound (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
          (measurable_ordinaryGap side) hl.1 hl.2 t (n + 1)
    _ < ∞ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one]
      have hq : ENNReal.ofReal ((2 : ℝ) / (2 + 1)) < 1 := by
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
        norm_num
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top
        ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hq)))

private lemma ae_exp_arrival_properties (side : Bool) (t : ℝ≥0) :
    ∀ᵐ g ∂gapMeasure 1 2, ∀ n : ℕ,
      0 < arrivalTime (ordinaryGap side) (n + 1) g ∧
        arrivalTime (ordinaryGap side) (n + 1) g ≠ t := by
  have hl := exponential_gap_laws side
  have hpos := PoissonProcess.ae_interarrival_pos (by norm_num : (0 : ℝ≥0) < 2) hl.1
  have hne : ∀ᵐ g ∂gapMeasure 1 2, ∀ n : ℕ, arrivalTime (ordinaryGap side) (n + 1) g ≠ t := by
    rw [ae_all_iff]
    intro n
    have h := PoissonProcess.hasLaw_arrivalTime (by norm_num : (0 : ℝ≥0) < 2) hl.1 hl.2 n
    apply (h.ae_iff (measurableSet_singleton (t : ℝ)).compl.mem).mpr
    rw [ae_iff]
    rw [show {a : ℝ | a ∉ ({(t : ℝ)} : Set ℝ)ᶜ} = {(t : ℝ)} by ext; simp]
    change ((volume : Measure ℝ).withDensity (gammaPDF (n + 1) 2)) {(t : ℝ)} = 0
    exact (withDensity_absolutelyContinuous (volume : Measure ℝ)
      (gammaPDF (n + 1) 2)) (measure_singleton (t : ℝ))
  filter_upwards [hpos, hne] with g hg hne n
  exact ⟨by simpa using (PoissonProcess.arrivalTime_strictMono hg (Nat.zero_lt_succ n)), hne n⟩

private noncomputable def anchorIndices (z : ℝ × GapSequence) : Set GapIndex :=
  {i | match i with
    | none => True
    | some (side, n) =>
      let t := arrivalTime (ordinaryGap side) (n + 1) z.2
      let x := if side then z.1 + t else z.1 - t
      0 < x ∧ x < 1}

private lemma measurable_anchorCard : Measurable (fun z => (anchorIndices z).ncard) := by
  apply measurable_ncard.comp
  apply Measurable.of_mem
  rintro (_ | ⟨side, n⟩)
  · exact measurable_const
  have ha : Measurable (fun z : ℝ × GapSequence =>
      arrivalTime (ordinaryGap side) (n + 1) z.2) :=
    (measurable_arrival (measurable_ordinaryGap side) (n + 1)).comp measurable_snd
  let x (z : ℝ × GapSequence) : ℝ := if side then
    z.1 + arrivalTime (ordinaryGap side) (n + 1) z.2
    else z.1 - arrivalTime (ordinaryGap side) (n + 1) z.2
  have hx : Measurable x := by
    unfold x
    split
    · exact measurable_fst.add ha
    · exact measurable_fst.sub ha
  exact measurableSet_setOfPred.mp
    ((measurableSet_lt measurable_const hx).inter (measurableSet_lt hx measurable_const))

private lemma obligateCount_anchor (ω : Sample) :
    obligateCount 1 ω = (anchorIndices (ω.2.1, ω.2.2.1)).ncard := by
  apply congrArg Set.ncard
  ext i
  cases i with
  | none => rfl
  | some i =>
    rcases i with ⟨side, n⟩
    simp only [obligateIndices, anchorIndices, Set.mem_ofPred_eq, NNReal.coe_one, one_mul]
    rfl

private lemma anchorCard_eq (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    let l := Real.toNNReal u
    let r := Real.toNNReal (1 - u)
    ∀ᵐ g ∂gapMeasure 1 2, (anchorIndices (u, g)).ncard =
      1 + PoissonProcess.count (ordinaryGap false) l g +
        PoissonProcess.count (ordinaryGap true) r g := by
  dsimp only
  let l := Real.toNNReal u
  let r := Real.toNNReal (1 - u)
  have hl : (l : ℝ) = u := Real.coe_toNNReal _ hu.1
  have hr : (r : ℝ) = 1 - u := Real.coe_toNNReal _ (sub_nonneg.mpr hu.2)
  filter_upwards [ae_finite_exp_arrivals false l, ae_finite_exp_arrivals true r,
    ae_exp_arrival_properties false l, ae_exp_arrival_properties true r] with g hL hR hAl hAr
  let L := {n : ℕ | arrivalTime (ordinaryGap false) (n + 1) g ≤ l}
  let R := {n : ℕ | arrivalTime (ordinaryGap true) (n + 1) g ≤ r}
  let fL (n : ℕ) : GapIndex := some (false, n)
  let fR (n : ℕ) : GapIndex := some (true, n)
  have hset : anchorIndices (u, g) = insert none (fL '' L ∪ fR '' R) := by
    ext i
    rcases i with _ | ⟨(_ | _), n⟩
    · simp [anchorIndices]
    · have hh := hAl n
      rw [hl] at hh
      suffices (0 < u - arrivalTime (ordinaryGap false) (n + 1) g ∧
          u - arrivalTime (ordinaryGap false) (n + 1) g < 1) ↔
          arrivalTime (ordinaryGap false) (n + 1) g ≤ u by
        simpa [anchorIndices, fL, fR, L, hl] using this
      exact ⟨fun h => by linarith [h.1], fun h => ⟨by
        have := lt_of_le_of_ne h hh.2
        linarith, by linarith [hh.1, hu.2]⟩⟩
    · have hh := hAr n
      rw [hr] at hh
      suffices (0 < u + arrivalTime (ordinaryGap true) (n + 1) g ∧
          u + arrivalTime (ordinaryGap true) (n + 1) g < 1) ↔
          arrivalTime (ordinaryGap true) (n + 1) g ≤ 1 - u by
        simpa [anchorIndices, fL, fR, R, hr] using this
      exact ⟨fun h => by linarith [h.2], fun h => ⟨by linarith [hh.1, hu.1], by
        have := lt_of_le_of_ne h hh.2
        linarith⟩⟩
  have hd : Disjoint (fL '' L) (fR '' R) := by simp [Set.disjoint_left, fL, fR]
  have hiL : Function.Injective fL := fun _ _ h => by simpa [fL] using h
  have hiR : Function.Injective fR := fun _ _ h => by simpa [fR] using h
  change (anchorIndices (u, g)).ncard = 1 + L.ncard + R.ncard
  rw [hset, Set.ncard_insert_of_notMem (by simp [fL, fR]) ((hL.image _).union (hR.image _)),
    Set.ncard_union_eq hd (hL.image _) (hR.image _),
    Set.ncard_image_of_injective _ hiL, Set.ncard_image_of_injective _ hiR]
  omega

private lemma lintegral_exponential_count (side : Bool) (t : ℝ≥0) :
    (∫⁻ g, (PoissonProcess.count (ordinaryGap side) t g : ℝ≥0∞) ∂gapMeasure 1 2) =
      ENNReal.ofReal (2 * (t : ℝ)) := by
  have hl := exponential_gap_laws side
  have h := PoissonProcess.hasLaw_count (by norm_num : (0 : ℝ≥0) < 2) hl.1 hl.2 t
  rw [h.lintegral_comp (f := fun n : ℕ => (n : ℝ≥0∞))
    Measurable.of_discrete.aemeasurable]
  simp only [← ENNReal.ofReal_natCast]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_natCast_poissonMeasure _)
    (ae_of_all _ fun _ => Nat.cast_nonneg _), integral_natCast_poissonMeasure]
  simp

private lemma obligate_mean_exponential : obligateMean 1 2 = 3 := by
  have := isProbabilityMeasure_gammaMeasure (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 2)
  have := model_probability (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
  let f (z : ℝ × GapSequence) := ((anchorIndices z).ncard : ℝ≥0∞)
  have hm : Measurable f := Measurable.of_discrete.comp measurable_anchorCard
  have hcond : (fun u => ∫⁻ g, f (u, g) ∂gapMeasure 1 2) =ᵐ[fractionMeasure] fun _ => 3 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with u hu
    let l := Real.toNNReal u
    let r := Real.toNNReal (1 - u)
    let A (g : GapSequence) := (PoissonProcess.count (ordinaryGap false) l g : ℝ≥0∞)
    let B (g : GapSequence) := (PoissonProcess.count (ordinaryGap true) r g : ℝ≥0∞)
    have hA : Measurable A := Measurable.of_discrete.comp
      (measurable_ncard.comp (Measurable.of_mem fun n => measurableSet_setOfPred.mp
        (measurableSet_le (measurable_arrival (measurable_ordinaryGap false) (n + 1))
          measurable_const)))
    have hC : (fun g => f (u, g)) =ᵐ[gapMeasure 1 2] fun g => 1 + A g + B g := by
      filter_upwards [anchorCard_eq u hu] with g hg
      change (↑(anchorIndices (u, g)).ncard : ℝ≥0∞) = _
      rw [hg]
      push_cast
      rfl
    have h1A : Measurable (fun g => (1 : ℝ≥0∞) + A g) := measurable_const.add hA
    rw [lintegral_congr_ae hC, lintegral_add_left h1A B,
      lintegral_add_left (measurable_const (a := (1 : ℝ≥0∞))) A,
      lintegral_const, measure_univ, mul_one]
    change 1 + (∫⁻ g, (PoissonProcess.count (ordinaryGap false) l g : ℝ≥0∞)
      ∂gapMeasure 1 2) + (∫⁻ g, (PoissonProcess.count (ordinaryGap true) r g : ℝ≥0∞)
        ∂gapMeasure 1 2) = 3
    rw [lintegral_exponential_count, lintegral_exponential_count,
      Real.coe_toNNReal _ hu.1, Real.coe_toNNReal _ (sub_nonneg.mpr hu.2), add_assoc,
      ← ENNReal.ofReal_add (by linarith [hu.1]) (by linarith [hu.2]),
      show (2 : ℝ) * u + 2 * (1 - u) = 2 by ring]
    norm_num
  have h := (fraction_gap_projection (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 2)).lintegral_comp hm
  rw [lintegral_prod f hm.aemeasurable, lintegral_congr_ae hcond, lintegral_const,
    measure_univ, mul_one] at h
  unfold obligateMean
  simp_rw [obligateCount_anchor]
  have hM : Measurable (fun ω : Sample => ((anchorIndices (ω.2.1, ω.2.2.1)).ncard : ℝ)) :=
    measurable_from_nat.comp (measurable_anchorCard.comp (by fun_prop))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Nat.cast_nonneg _)
    hM.aestronglyMeasurable]
  simpa only [f, ENNReal.ofReal_natCast, ENNReal.toReal_ofNat] using congrArg ENNReal.toReal h

private lemma segregation_independent {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    IndepFun (fun ω b => segregation b ω)
      (fun ω => (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1)) (modelMeasure v r) := by
  have := isProbabilityMeasure_gammaMeasure hv hr
  have := isProbabilityMeasure_gammaMeasure (show 0 < v + 1 by positivity) hr
  have := model_probability hv hr
  let μ := gammaMeasure (v + 1) r
  let U := fractionMeasure
  let G := gapMeasure v r
  let C := choiceMeasure
  let S := segregationMeasure
  let M := μ.prod (U.prod (G.prod C))
  have h₁ := (measurePreserving_prodAssoc G C S).symm MeasurableEquiv.prodAssoc
  have h₂ := (measurePreserving_prodAssoc U (G.prod C) S).symm MeasurableEquiv.prodAssoc
  have h₃ := (measurePreserving_prodAssoc μ (U.prod (G.prod C)) S).symm MeasurableEquiv.prodAssoc
  have h : MeasurePreserving (fun ω : Sample => ((ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1),
      ω.2.2.2.2)) (modelMeasure v r) (M.prod S) :=
    h₃.comp ((MeasurePreserving.id μ).prod (h₂.comp ((MeasurePreserving.id U).prod h₁)))
  apply IndepFun.symm
  change IndepFun (fun ω : Sample => (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1))
    (fun ω : Sample => ω.2.2.2.2) _
  refine indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop) |>.2 ?_
  exact h.map_eq.trans (congrArg₂ Measure.prod (measurePreserving_fst.comp h).map_eq
    (measurePreserving_snd.comp h).map_eq).symm

private lemma calibration_likelihood (u δ : ℝ) :
    0 < calibrationLikelihood u δ ∧ calibrationLikelihood u δ ≤ 1 ∧
      (calibrationLikelihood u δ = 1 ↔ u = 2) := by
  have hden : 0 < (0.05 : ℝ) ^ 2 + δ ^ 2 := by nlinarith [sq_nonneg δ]
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (div_nonneg (sq_nonneg _) hden.le)), ?_⟩
  rw [calibrationLikelihood, Real.exp_eq_one_iff, neg_eq_zero,
    calibrationDiscrepancy, div_eq_zero_iff, or_iff_left hden.ne', pow_eq_zero_iff two_ne_zero]
  exact sub_eq_zero.trans eq_comm

/-- **Two-sided stationary gamma chiasma construction, obligate variant and calibration.**
For every real shape `v ≥ 1`, ordinary gaps have shape `v` and rate `2v`. The independent
product construction uses the length-biased origin-containing gap and a uniform origin within
it. It is a probability
measure with independent gaps of the ordinary gamma law, independent uniform chiasma choices
and independent uniform segregations, the segregations independent of the rest. Window counts
are measurable, almost surely finite and integrable; their joint law is invariant under shifts
along the whole line; and the chiasma count is almost surely monotone in map length. The
obligate uniform-anchor variant has almost surely finitely many points and at least one; at
shape one and rate two its one-Morgan mean is three. The pseudo-likelihood `exp (−D)` of the
calibration discrepancy `D` lies in `(0, 1]` and equals one exactly when the simulated mean is
two.

Source: W. Wong, E. A. Wenger, D. L. Hartl and D. F. Wirth, "Modeling the genetic relatedness
of Plasmodium falciparum parasites following meiotic recombination and cotransmission",
PLoS Computational Biology 14 (2018), e1005923, https://doi.org/10.1371/journal.pcbi.1005923,
Methods, "Simulating meiosis and recombination" and "Model selection: Non-obligate vs
obligate chiasma model", where the obligate variant's parameters are calibrated by
simulation. -/
public theorem gamma_chiasma_calibration (v : ℝ) (hv : 1 ≤ v) :
    let P := modelMeasure v (2 * v)
    IsProbabilityMeasure P ∧
    (∀ i : Bool × ℕ, HasLaw (gap i.1 i.2) (gammaMeasure v (2 * v)) P) ∧
    iIndepFun (fun i : Bool × ℕ => gap i.1 i.2) P ∧
    (∀ a : ℝ, ∀ ℓ : ℝ≥0, Measurable (windowCount a ℓ) ∧
      (∀ᵐ ω ∂P, (windowIndices a ℓ ω).Finite) ∧
      Integrable (fun ω => (windowCount a ℓ ω : ℝ)) P) ∧
    (∀ a : ℝ, ∀ n : ℕ, ∀ s : Fin n → ℝ, ∀ ℓ : Fin n → ℝ≥0,
      P.map (fun ω i => windowCount (a + s i) (ℓ i) ω) =
        P.map (fun ω i => windowCount (s i) (ℓ i) ω)) ∧
    (∀ᵐ ω ∂P, Monotone fun t => chiasmaCount t ω) ∧
    (∀ i : Bool × ℕ, HasLaw (chiasmaChoice i) (uniformOn univ) P) ∧
    iIndepFun chiasmaChoice P ∧
    (∀ b : ℕ, HasLaw (segregation b) (uniformOn univ) P) ∧
    iIndepFun segregation P ∧
    IndepFun (fun ω b => segregation b ω)
      (fun ω => (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1)) P ∧
    (∀ r : ℝ, 0 < r → ∀ ℓ : ℝ≥0, 0 < ℓ →
      ∀ᵐ ω ∂modelMeasure v r, (obligateIndices ℓ ω).Finite ∧ 1 ≤ obligateCount ℓ ω) ∧
    obligateMean 1 2 = 3 ∧
    (∀ u δ : ℝ, 0 < calibrationLikelihood u δ ∧ calibrationLikelihood u δ ≤ 1 ∧
      (calibrationLikelihood u δ = 1 ↔ u = 2))
    := by
  have hv' : 0 < v := zero_lt_one.trans_le hv
  have hr : 0 < 2 * v := by positivity
  have := model_probability hv' hr
  have := isProbabilityMeasure_gammaMeasure hv' hr
  have hg := gap_laws hv' hr
  have hc := projected_independent (choice_projection hv' hr)
  have hs := projected_independent (segregation_projection hv' hr)
  exact ⟨inferInstance, hg.1, hg.2, fun a ℓ => ⟨measurable_windowCount a ℓ,
    window_finite_integrable hv' hr a ℓ⟩, window_stationary hv' hr, chiasma_monotone hv' hr,
    hc.1, hc.2, hs.1, hs.2, segregation_independent hv' hr,
    fun r hr ℓ _ => obligate_finite hv' hr ℓ, obligate_mean_exponential,
    calibration_likelihood⟩

end WantedExt.Biology.GammaChiasmaWanted
