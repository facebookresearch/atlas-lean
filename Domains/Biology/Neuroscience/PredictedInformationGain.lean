/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.BayesianMissingInformation
public import Mathlib.Probability.Independence.Basic
import MathlibExt.InformationTheory.FiniteKLChange
import Mathlib.Probability.Independence.Integration

/-! # Predicted information gain from observing a transition -/

@[expose] public section

namespace WantedExt.Biology.PredictedInformationGainWanted

open MeasureTheory ProbabilityTheory InformationTheory
open WantedExt.Biology.BayesianMissingInformationWanted
open scoped ENNReal

open Classical in
/-- For a law `μ` on a measurable parameter space, a random transition kernel `Θ` with measurable
state space, an action `a`, current state `s` and observation `y`, weight `μ` by `Θ(ω,a,s,y)`
and divide by the predictive mass of `{y}`; keep `μ` unchanged if that mass vanishes.

Sources: Little and Sommer, *Learning and exploration in action-perception loops*, Appendix A3,
https://doi.org/10.3389/fncir.2013.00037; the null-observation convention is specified here. -/
noncomputable def posteriorAfterTransition {Ω A S : Type*} [mΩ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] (μ : Measure Ω) (Θ : Ω → A → S → PMF S)
    (a : A) (s y : S) : Measure Ω :=
  let p := predictiveNextState μ Θ a s {y}
  if p = 0 then μ else p⁻¹ • μ.withDensity (fun ω ↦ Θ ω a s y)

open Classical in
/-- For three kernels on finite action and state spaces, subtract the updated missing information
from the previous missing information, in bits, if both are finite; otherwise return zero.

Sources: Little and Sommer, *Learning and exploration in action-perception loops*, Eq. (6),
https://doi.org/10.3389/fncir.2013.00037; the fallback on infinite costs is specified here. -/
noncomputable def informationGain {A S : Type*} [finA : Fintype A] [finS : Fintype S]
    (Θ estimate updated : A → S → PMF S) : ℝ :=
  if missingInformation Θ estimate < ∞ ∧ missingInformation Θ updated < ∞ then
    (missingInformation Θ estimate).toReal - (missingInformation Θ updated).toReal
  else 0

/-- For a parameter law `μ` on a measurable space and kernels on finite action and state spaces,
integrate the signed information gain after `a` at `s`, averaging over `y` with its conditional
mass `Θ(ω,a,s,y)` at the same parameter `ω`. The estimate and each outcome's update are fixed.

Sources: Little and Sommer, *Learning and exploration in action-perception loops*, Theorem 2,
https://doi.org/10.3389/fncir.2013.00037. -/
noncomputable def predictedInformationGain {Ω A S : Type*} [mΩ : MeasurableSpace Ω]
    [finA : Fintype A] [finS : Fintype S] (μ : Measure Ω) (Θ : Ω → A → S → PMF S)
    (estimate : A → S → PMF S) (updated : S → A → S → PMF S) (a : A) (s : S) : ℝ :=
  ∫ ω, ∑ y, (Θ ω a s y).toReal * informationGain (Θ ω) estimate (updated y) ∂μ

section Bounds

variable {Ω A S : Type*} [mΩ : MeasurableSpace Ω] [mS : MeasurableSpace S]
  [singletons : MeasurableSingletonClass S]

private theorem entry_measurable {P : Ω → PMF S} (hP : Measurable fun ω ↦ (P ω).toMeasure)
    (t : S) : Measurable fun ω ↦ P ω t := by
  simpa only [Function.comp_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton t)]
    using (Measure.measurable_coe (measurableSet_singleton t)).comp hP

omit mS singletons in
private theorem entry_norm_le_one (p : PMF S) (t : S) : ‖(p t).toReal‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_le_coe_of_le_coe (b := 1) (p.coe_le_one t)

private theorem entry_integrable {ν : Measure Ω} [finite : IsFiniteMeasure ν] {P : Ω → PMF S}
    (hP : Measurable fun ω ↦ (P ω).toMeasure) (t : S) : Integrable (fun ω ↦ (P ω t).toReal) ν :=
  (integrable_const (1 : ℝ)).mono' ((entry_measurable hP t).ennreal_toReal.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ entry_norm_le_one (P ω) t)

private theorem support_of_mean [cntA : Countable A] [cntS : Countable S] {ν : Measure Ω}
    [finite : IsFiniteMeasure ν] {Θ : Ω → A → S → PMF S} {q : A → S → PMF S}
    (hΘ : ∀ b r, Measurable fun ω ↦ (Θ ω b r).toMeasure)
    (hm : ∀ b r t, (q b r t).toReal = ∫ ω, (Θ ω b r t).toReal ∂ν) :
    ∀ᵐ ω ∂ν, ∀ b r t, q b r t = 0 → Θ ω b r t = 0 := by
  simp only [ae_all_iff]
  intro b r t hz
  have h0 : (∫ ω, (Θ ω b r t).toReal ∂ν) = 0 := by rw [← hm, hz, ENNReal.toReal_zero]
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
    (entry_integrable (hΘ b r) t)).mp h0] with ω hω
  exact ((ENNReal.toReal_eq_zero_iff _).mp hω).resolve_right ((Θ ω b r).apply_ne_top t)

variable [finA : Fintype A] [finS : Fintype S]

-- A uniform, finite bound after ignoring coordinates that the true row never charges.
private noncomputable def costBound (q : A → S → PMF S) : NNReal :=
  ∑ b, ∑ r, ∑ t, (surprisal (q b r t)).toNNReal

omit mS singletons in
private theorem cost_le_bound {p q : A → S → PMF S}
    (hs : ∀ b r t, q b r t = 0 → p b r t = 0) : missingInformation p q ≤ costBound q := by
  unfold missingInformation costBound
  simp only [ENNReal.ofNNReal_finsetSum]
  refine Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
  apply (tsub_le_self : _ - _ ≤ _).trans
  unfold crossEntropy
  apply Finset.sum_le_sum
  intro t _
  by_cases hz : q b r t = 0
  · simp [hs b r t hz]
  · rw [ENNReal.coe_toNNReal ((surprisal_eq_top_iff.not).mpr hz)]
    exact mul_le_of_le_one_left zero_le ((p b r).coe_le_one t)

private theorem real_cost {p q : A → S → PMF S}
    (hs : ∀ b r t, q b r t = 0 → p b r t = 0) :
    (missingInformation p q).toReal = ∑ b, ∑ r,
      (klDiv (p b r).toMeasure (q b r).toMeasure).toReal / Real.log 2 := by
  have hk b r := klDiv_ne_top (toMeasure_absolutelyContinuous (hs b r))
    (Integrable.of_finite (f := llr (p b r).toMeasure (q b r).toMeasure))
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [missingInformation, crossEntropy_eq_shannonEntropy_add_klDiv,
    ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
  have hfinite b r : klDiv (p b r).toMeasure (q b r).toMeasure / ENNReal.ofReal (Real.log 2) ≠ ∞ :=
    ENNReal.div_ne_top (hk b r) (ENNReal.ofReal_ne_zero_iff.mpr hlog)
  rw [ENNReal.toReal_sum (fun b _ ↦ ENNReal.sum_ne_top.mpr fun r _ ↦ hfinite b r)]
  simp only [ENNReal.toReal_sum (fun r _ ↦ hfinite _ r), ENNReal.toReal_div,
    ENNReal.toReal_ofReal hlog.le]

private theorem gain_eq_row {p q u : A → S → PMF S} {a : A} {s : S}
    (hq : ∀ b r t, q b r t = 0 → p b r t = 0) (hu : ∀ b r t, u b r t = 0 → p b r t = 0)
    (hrow : ∀ b r, (b, r) ≠ (a, s) → u b r = q b r) :
    informationGain p q u = ∑ t, (p a s t).toReal * Real.logb 2 ((u a s t).toReal /
      (q a s t).toReal) := by
  classical
  rw [informationGain, ite_eq_left ⟨(cost_le_bound hq).trans_lt ENNReal.coe_lt_top,
    (cost_le_bound hu).trans_lt ENNReal.coe_lt_top⟩, real_cost hq, real_cost hu,
    ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single s]
  · rw [← sub_div, toReal_klDiv_sub_toReal_klDiv (hq a s) (hu a s), Finset.sum_div]
    simp only [Real.logb, mul_div_assoc]
  · intro r _ hr
    rw [hrow a r (by simp [hr]), sub_self]
  · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro r _
    rw [hrow b r (by simp [hb]), sub_self]
  · simp

end Bounds

/-- **Predicted information gain.** Let `μ` be the posterior probability law of a random
controllable Markov kernel `Θ` on finite nonempty action and state spaces with measurable
singleton states. Assume its rows are measurable and their real-valued probability vectors are
independent under `μ`. Let `estimate` be its coordinatewise mean. For action `a` at state `s`,
let `updated y` be the mean after reweighting by the likelihood of `y` if the predictive mass
is nonzero, and the original estimate otherwise. The chosen action and state witness both
nonemptiness conditions.

The expected original missing information is finite. For each possible observation the posterior
is normalized, other rows are unchanged, and under its likelihood-weighted law both costs are
almost surely finite and their decrease is the true row's mean log ratio in bits. This gain is
jointly integrable after averaging over outcomes. All updated-to-original row divergences are
finite, and predicted gain is their nonnegative predictive average in bits. Zero-mass states
contribute zero; no full-support assumption or finite parameter space is needed.

Sources: Little and Sommer, *Learning and exploration in action-perception loops*, §3.1,
Eqs. (6)–(7), Theorem 2 and Appendix A3, https://doi.org/10.3389/fncir.2013.00037.
The independent-row hypothesis is explicit here; support and finiteness are derived here. -/
theorem predictedInformationGain_eq_sum_klDiv {Ω A S : Type*} [mΩ : MeasurableSpace Ω]
    [finA : Fintype A] [_neA : Nonempty A] [finS : Fintype S] [_neS : Nonempty S]
    [mS : MeasurableSpace S] [singletons : MeasurableSingletonClass S]
    (μ : Measure Ω) [prob : IsProbabilityMeasure μ] (Θ : Ω → A → S → PMF S)
    (hΘ : ∀ b r, Measurable (fun ω ↦ (Θ ω b r).toMeasure))
    (hindep : iIndepFun (fun (i : A × S) ω ↦ fun t ↦ (Θ ω i.1 i.2 t).toReal) μ)
    (estimate : A → S → PMF S)
    (hmean : ∀ b r t, (estimate b r t).toReal = ∫ ω, (Θ ω b r t).toReal ∂μ)
    (a : A) (s : S) (updated : S → A → S → PMF S)
    (hupdated : ∀ y, estimate a s y ≠ 0 → ∀ b r t, (updated y b r t).toReal =
      ∫ ω, (Θ ω b r t).toReal ∂posteriorAfterTransition μ Θ a s y)
    (hzero : ∀ y, estimate a s y = 0 → updated y = estimate) :
    expectedMissingInformation μ Θ estimate < ∞ ∧
    (∀ y, estimate a s y ≠ 0 → IsProbabilityMeasure (posteriorAfterTransition μ Θ a s y) ∧
      (∀ b r, (b, r) ≠ (a, s) → updated y b r = estimate b r) ∧
      (∀ᵐ ω ∂μ.withDensity (fun ω ↦ Θ ω a s y),
        missingInformation (Θ ω) estimate < ∞ ∧ missingInformation (Θ ω) (updated y) < ∞ ∧
        informationGain (Θ ω) estimate (updated y) = ∑ t, (Θ ω a s t).toReal *
          Real.logb 2 ((updated y a s t).toReal / (estimate a s t).toReal))) ∧
    Integrable (fun ω ↦ ∑ y, (Θ ω a s y).toReal * informationGain (Θ ω) estimate (updated y)) μ ∧
    (∀ y, klDiv (updated y a s).toMeasure (estimate a s).toMeasure < ∞) ∧
    predictedInformationGain μ Θ estimate updated a s = ∑ y, (estimate a s y).toReal *
      ((klDiv (updated y a s).toMeasure (estimate a s).toMeasure).toReal / Real.log 2) ∧
    0 ≤ predictedInformationGain μ Θ estimate updated a s := by
  classical
  let w (y : S) (ω : Ω) := Θ ω a s y
  let ν (y : S) := μ.withDensity (w y)
  let post (y : S) := posteriorAfterTransition μ Θ a s y
  let x (b : A) (r t : S) (ω : Ω) := (Θ ω b r t).toReal
  let c (y t : S) := Real.logb 2 ((updated y a s t).toReal / (estimate a s t).toReal)
  have hs := support_of_mean hΘ hmean
  have hw (y) : Measurable (w y) := entry_measurable (hΘ a s) y
  have hx b r t : Integrable (x b r t) μ := entry_integrable (hΘ b r) t
  have hmass y : (∫⁻ ω, w y ω ∂μ) = estimate a s y := by
    rw [← ENNReal.ofReal_toReal ((estimate a s).apply_ne_top y), hmean,
      ofReal_integral_eq_lintegral_ofReal (hx a s y) (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
    simp only [w, x, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  have hpost y (hy : estimate a s y ≠ 0) : post y = (estimate a s y)⁻¹ • ν y := by
    have hpred : predictiveNextState μ Θ a s {y} = estimate a s y := by
      rw [predictiveNextState, Measure.bind_apply (measurableSet_singleton y) (hΘ a s).aemeasurable]
      simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)] using hmass y
    simp [post, posteriorAfterTransition, hpred, hy, ν, w]
  have hprob y (hy : estimate a s y ≠ 0) : IsProbabilityMeasure (post y) := by
    constructor
    rw [hpost y hy, smul_apply]
    change (estimate a s y)⁻¹ * μ.withDensity (w y) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hmass,
      ENNReal.inv_mul_cancel hy ((estimate a s).apply_ne_top y)]
  have hscale y (hy : estimate a s y ≠ 0) : estimate a s y • post y = ν y := by
    rw [hpost y hy, smul_smul, ENNReal.mul_inv_cancel hy ((estimate a s).apply_ne_top y), one_smul]
  -- The weighted coordinate moment is the normalizing mass times the new posterior mean.
  have hmom y b r t : (∫ ω, x a s y ω * x b r t ω ∂μ) =
      (estimate a s y).toReal * (updated y b r t).toReal := by
    by_cases hy : estimate a s y = 0
    · rw [hy, ENNReal.toReal_zero, zero_mul]
      apply integral_eq_zero_of_ae
      filter_upwards [hs] with ω hω
      simp [x, hω a s y hy]
    · have hd := integral_withDensity_eq_integral_toReal_smul (μ := μ) (hw y)
          (ae_of_all _ fun ω ↦ (Θ ω a s).apply_lt_top y) (x b r t)
      calc
        _ = ∫ ω, x b r t ω ∂ν y := hd.symm
        _ = _ := by rw [← hscale y hy, integral_smul_measure, hupdated y hy]; rfl
  have hoff y (hy : estimate a s y ≠ 0) b r (hd : (b, r) ≠ (a, s)) :
      updated y b r = estimate b r := by
    ext t
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    apply mul_left_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hy, (estimate a s).apply_ne_top y⟩)
    have hi : IndepFun (x a s y) (x b r t) μ := (hindep.indepFun (Ne.symm hd)).comp
      (measurable_pi_apply y) (measurable_pi_apply t)
    rw [← hmom, hmean a s y, hmean b r t]
    exact hi.integral_mul_eq_mul_integral (hx a s y).1 (hx b r t).1
  have hgood y (hy : estimate a s y ≠ 0) : ∀ᵐ ω ∂ν y,
      missingInformation (Θ ω) estimate < ∞ ∧ missingInformation (Θ ω) (updated y) < ∞ ∧
      informationGain (Θ ω) estimate (updated y) = ∑ t, x a s t ω * c y t := by
    let posteriorProb : IsProbabilityMeasure (post y) := hprob y hy
    have hs' := support_of_mean (ν := post y) hΘ (hupdated y hy)
    have hu := Measure.ae_smul_measure hs' (estimate a s y)
    rw [hscale y hy] at hu
    filter_upwards [hu, (withDensity_absolutelyContinuous μ (w y)).ae_le hs] with ω h1 h2
    exact ⟨(cost_le_bound h2).trans_lt ENNReal.coe_lt_top,
      (cost_le_bound h1).trans_lt ENNReal.coe_lt_top, gain_eq_row h2 h1 (hoff y hy)⟩
  have habs y t (ht : estimate a s t = 0) : updated y a s t = 0 := by
    by_cases hy : estimate a s y = 0
    · rw [hzero y hy, ht]
    have hz : (∫ ω, x a s y ω * x a s t ω ∂μ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hs] with ω hω
      simp [x, hω a s t ht]
    rw [hmom] at hz
    exact ((ENNReal.toReal_eq_zero_iff _).mp ((mul_eq_zero.mp hz).resolve_left
      (ENNReal.toReal_ne_zero.mpr ⟨hy, PMF.apply_ne_top _ _⟩))).resolve_right (PMF.apply_ne_top _ _)
  -- Replace the signed cost decrease only where the outcome has positive weight.
  let term y t ω := x a s y ω * x a s t ω * c y t
  have heq y : (fun ω ↦ x a s y ω * informationGain (Θ ω) estimate (updated y)) =ᵐ[μ]
      fun ω ↦ ∑ t, term y t ω := by
    by_cases hy : estimate a s y = 0
    · filter_upwards [hs] with ω hω
      simp [term, x, hω a s y hy]
    · filter_upwards [(ae_withDensity_iff (hw y)).mp (hgood y hy)] with ω hω
      by_cases h : w y ω = 0
      · change Θ ω a s y = 0 at h
        simp [term, x, h]
      · rw [(hω h).2.2, Finset.mul_sum]
        simp only [term, mul_assoc]
  have hint y t : Integrable (term y t) μ :=
    ((hx a s t).bdd_mul (hx a s y).1
      (ae_of_all _ fun ω ↦ entry_norm_le_one (Θ ω a s) y)).mul_const _
  have hrowInt y := (integrable_finsetSum Finset.univ (fun t _ ↦ hint y t)).congr (heq y).symm
  have hsum : predictedInformationGain μ Θ estimate updated a s = ∑ y, (estimate a s y).toReal *
      ((klDiv (updated y a s).toMeasure (estimate a s).toMeasure).toReal / Real.log 2) := by
    unfold predictedInformationGain
    rw [integral_finsetSum _ (fun y _ ↦ hrowInt y)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [integral_congr_ae (heq y), integral_finsetSum _ (fun t _ ↦ hint y t),
      toReal_klDiv_toMeasure (habs y), Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [show (∫ ω, term y t ω ∂μ) = _ from integral_mul_const (c y t) _, hmom]
    simp only [c, Real.logb, mul_div_assoc, mul_assoc]
  refine ⟨?_, fun y hy ↦ ⟨hprob y hy, hoff y hy, hgood y hy⟩,
    integrable_finsetSum Finset.univ (fun y _ ↦ hrowInt y), fun y ↦ ?_, hsum, ?_⟩
  · calc
      expectedMissingInformation μ Θ estimate ≤ ∫⁻ _, (costBound estimate : ℝ≥0∞) ∂μ :=
        lintegral_mono_ae (hs.mono fun _ h ↦ cost_le_bound h)
      _ < ∞ := by simp [lintegral_const]
  · exact (klDiv_ne_top (toMeasure_absolutelyContinuous (habs y)) Integrable.of_finite).lt_top
  · rw [hsum]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (div_nonneg ENNReal.toReal_nonneg (Real.log_nonneg one_le_two))

end WantedExt.Biology.PredictedInformationGainWanted
