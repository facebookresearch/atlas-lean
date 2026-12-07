/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.SetAccumulate
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Evolutionary rescue from de novo mutations

The successful-lineage intensity under deterministic wild-type decline, the
nonhomogeneous Poisson counting process of successful mutant lineages, and the
probability of rescue. Under a probability measure, for an `IsRescueProcess`
with nonnegative `Nbar` and `lambda0`, decline `lambda0 < mu0`, and `ν` and
`pEst` in `[0,1]`, the main theorem (see its docstring for the exact statement)
proves the rescue probability formula `1 - exp (-∫₀^∞ intensity)` and evaluates
the total intensity in closed form as
`ν * lambda0 * Nbar / (mu0 - lambda0) * pEst`. For the plasmid copy-number
comparison, with the first-order mutation model `ν = u * n`, positive `u`,
`lambda0` and `Nbar`, `u * n₁ ≤ 1` and `u * n₂ ≤ 1`, `pEst(n₁)` and `pEst(n₂)`
in `[0,1]`, and common `Nbar`, `lambda0` and `mu0` under decline, with a rescue
process for each copy number, rescue is more likely for `n₁` than for `n₂`
exactly when `n₁ * pEst(n₁) > n₂ * pEst(n₂)`.

Sources: M. Santer and H. Uecker, "Evolutionary Rescue and Drug Resistance on Multicopy
Plasmids", Genetics 215 (2020), 847–868, "The Model", Equations 2–3,
https://doi.org/10.1534/genetics.119.303012.
H. A. Orr and R. L. Unckless, "Population extinction and the genetics of adaptation",
American Naturalist 172 (2008), 160–169, https://doi.org/10.1086/589460.
-/

@[expose] public section

namespace WantedExt.Biology.DeNovoEvolutionaryRescueWanted

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- The successful-lineage intensity under deterministic wild-type decline:
`N(t) = Nbar * exp (-(mu0 - lambda0) * t)`, division-associated mutation probability `ν`,
and independent establishment probability `pEst` for each single-cell founder. -/
noncomputable def successfulLineageIntensity (Nbar lambda0 mu0 ν pEst t : ℝ) : ℝ :=
  ν * lambda0 * (Nbar * Real.exp (-(mu0 - lambda0) * t)) * pEst

/-- A nonhomogeneous Poisson counting process of successful mutant lineages. It starts
at zero, has nondecreasing paths almost surely and independent increments, and its
increment over `(s,t]` has Poisson mean equal to the integral of the model's intensity. -/
def IsRescueProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : ℝ≥0 → Ω → ℕ) (Nbar lambda0 mu0 ν pEst : ℝ) : Prop :=
  (∀ᵐ ω ∂P, C 0 ω = 0) ∧
  (∀ᵐ ω ∂P, Monotone fun t => C t ω) ∧
  HasIndepIncrements C P ∧
  ∀ s t : ℝ≥0, s ≤ t →
    HasLaw (fun ω => C t ω - C s ω)
      (poissonMeasure (Real.toNNReal
        (∫ x in Ioc (s : ℝ) (t : ℝ), successfulLineageIntensity Nbar lambda0 mu0 ν pEst x))) P

/-- Probability of at least one successful lineage at some finite integer observation
time. For a nondecreasing counting path, this detects a lineage arising at any finite time. -/
noncomputable def rescueProbability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : ℝ≥0 → Ω → ℕ) : ℝ :=
  P.real {ω | ∃ k : ℕ, 0 < C (k : ℝ≥0) ω}

/-- Pointwise nonnegativity of the successful-lineage intensity. -/
private theorem intensity_nonneg (Nbar lambda0 mu0 ν pEst t : ℝ)
    (hNbar : 0 ≤ Nbar) (hlambda0 : 0 ≤ lambda0)
    (hν : ν ∈ Icc 0 1) (hpEst : pEst ∈ Icc 0 1) :
    0 ≤ successfulLineageIntensity Nbar lambda0 mu0 ν pEst t := by
  have hν0 : 0 ≤ ν := (mem_Icc.mp hν).1
  have hp0 : 0 ≤ pEst := (mem_Icc.mp hpEst).1
  unfold successfulLineageIntensity
  positivity

/-- The intensity as a constant multiple of a decaying exponential. -/
private theorem intensity_eq_const_mul_exp (Nbar lambda0 mu0 ν pEst t : ℝ) :
    successfulLineageIntensity Nbar lambda0 mu0 ν pEst t =
      (ν * lambda0 * Nbar * pEst) * Real.exp (-(mu0 - lambda0) * t) := by
  unfold successfulLineageIntensity
  ring

/-- Integrability of the intensity over `(0, ∞)` under wild-type decline. -/
private theorem integrableOn_intensity_Ioi (Nbar lambda0 mu0 ν pEst : ℝ)
    (hdecline : lambda0 < mu0) :
    IntegrableOn (fun t => successfulLineageIntensity Nbar lambda0 mu0 ν pEst t)
      (Ioi (0 : ℝ)) := by
  have ha : -(mu0 - lambda0) < 0 := neg_lt_zero.mpr (sub_pos.mpr hdecline)
  have hbase : Integrable (fun x : ℝ => Real.exp (-(mu0 - lambda0) * x))
      (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_exp_mul_Ioi ha 0
  have hmul := Integrable.const_mul hbase (ν * lambda0 * Nbar * pEst)
  refine hmul.congr ?_
  filter_upwards with t
  exact (intensity_eq_const_mul_exp Nbar lambda0 mu0 ν pEst t).symm

/-- Closed form of the total intensity over `(0, ∞)`. -/
private theorem setIntegral_intensity_Ioi (Nbar lambda0 mu0 ν pEst : ℝ)
    (hdecline : lambda0 < mu0) :
    (∫ t in Ioi (0 : ℝ), successfulLineageIntensity Nbar lambda0 mu0 ν pEst t) =
      ν * lambda0 * Nbar / (mu0 - lambda0) * pEst := by
  have ha : -(mu0 - lambda0) < 0 := neg_lt_zero.mpr (sub_pos.mpr hdecline)
  have hcongr : (fun t => successfulLineageIntensity Nbar lambda0 mu0 ν pEst t)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t => (ν * lambda0 * Nbar * pEst) * Real.exp (-(mu0 - lambda0) * t)) := by
    filter_upwards with t
    exact intensity_eq_const_mul_exp Nbar lambda0 mu0 ν pEst t
  rw [integral_congr_ae hcongr, integral_const_mul,
    integral_exp_mul_Ioi ha (0 : ℝ)]
  simp only [mul_zero, Real.exp_zero]
  rw [neg_div_neg_eq]
  ring

/-- The increment over `(0, k]` is positive with probability `1 - exp (-∫)`. -/
private theorem prob_increment_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (C : ℝ≥0 → Ω → ℕ)
    (Nbar lambda0 mu0 ν pEst : ℝ) (hNbar : 0 ≤ Nbar) (hlambda0 : 0 ≤ lambda0)
    (hν : ν ∈ Icc 0 1) (hpEst : pEst ∈ Icc 0 1)
    (hprocess : IsRescueProcess P C Nbar lambda0 mu0 ν pEst) (k : ℕ) :
    P.real {ω | 0 < C (k : ℝ≥0) ω - C 0 ω} =
      1 - Real.exp (-(∫ x in Ioc (0 : ℝ) (k : ℝ),
        successfulLineageIntensity Nbar lambda0 mu0 ν pEst x)) := by
  have hLaw := hprocess.2.2.2 0 (k : ℝ≥0) zero_le
  simp only [NNReal.coe_zero, NNReal.coe_natCast] at hLaw
  have hset : {n : ℕ | 0 < n} = {0}ᶜ := by
    ext n
    simp only [mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun h => ne_of_gt h, fun h => Nat.pos_of_ne_zero h⟩
  have hmeas : MeasurableSet {n : ℕ | 0 < n} := by
    rw [hset]
    exact (measurableSet_singleton 0).compl
  have hmnonneg : 0 ≤ ∫ x in Ioc (0 : ℝ) (k : ℝ),
      successfulLineageIntensity Nbar lambda0 mu0 ν pEst x := by
    apply integral_nonneg_of_ae
    exact Filter.Eventually.of_forall (fun t =>
      intensity_nonneg Nbar lambda0 mu0 ν pEst t hNbar hlambda0 hν hpEst)
  have htr : P.real {ω | 0 < C (k : ℝ≥0) ω - C 0 ω} =
      (poissonMeasure (Real.toNNReal (∫ x in Ioc (0 : ℝ) (k : ℝ),
        successfulLineageIntensity Nbar lambda0 mu0 ν pEst x))).real {n : ℕ | 0 < n} :=
    hLaw.measureReal_eq hmeas
  rw [hset, probReal_compl_eq_one_sub (measurableSet_singleton 0),
    poissonMeasure_real_singleton _ 0] at htr
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at htr
  rw [Real.coe_toNNReal _ hmnonneg] at htr
  exact htr

/-- **Evolutionary rescue from de novo mutations.** With nonnegative initial abundance
and division rate, death rate `mu0 > lambda0`, mutation probability `ν ∈ [0,1]` and single-cell
establishment probability `pEst ∈ [0,1]`, a Poisson process of successful lineages with
intensity `ν * lambda0 * Nbar * exp (-(mu0 - lambda0) * t) * pEst` rescues the population with
probability `1 - exp (-∫₀^∞ intensity)`, equal to
`1 - exp (-(ν * lambda0 * Nbar / (mu0 - lambda0) * pEst))`.
These equalities are exact within the deterministic-decline, rare-mutant Poisson model;
its application to the biological population is the source's approximation.

For two plasmid copy numbers, use the first-order mutation model `ν = u * n`, common
wild-type abundance and rates, and a copy-dependent establishment probability. When
`u`, `lambda0` and `Nbar` are positive, rescue is more likely for `n₁` than for `n₂` exactly
when `n₁ * pEst(n₁) > n₂ * pEst(n₂)`. The effective mutation probabilities must lie in
`[0,1]`. Positivity of the common mutation/division/abundance factor is the nondegenerate
source regime needed for this strict comparison; the main formula permits zero factors.

Sources: M. Santer and H. Uecker, "Evolutionary Rescue and Drug Resistance on Multicopy
Plasmids", Genetics 215 (2020), 847–868, "The Model", Equations 2–3,
https://doi.org/10.1534/genetics.119.303012.
H. A. Orr and R. L. Unckless, "Population extinction and the genetics of adaptation",
American Naturalist 172 (2008), 160–169, https://doi.org/10.1086/589460. -/
public theorem de_novo_evolutionary_rescue {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (C : ℝ≥0 → Ω → ℕ)
    (Nbar lambda0 mu0 ν pEst : ℝ) (hNbar : 0 ≤ Nbar) (hlambda0 : 0 ≤ lambda0)
    (hdecline : lambda0 < mu0) (hν : ν ∈ Icc 0 1) (hpEst : pEst ∈ Icc 0 1)
    (hprocess : IsRescueProcess P C Nbar lambda0 mu0 ν pEst) :
    rescueProbability P C =
      1 - Real.exp (-(∫ t in Ioi (0 : ℝ),
        successfulLineageIntensity Nbar lambda0 mu0 ν pEst t)) ∧
    (∫ t in Ioi (0 : ℝ), successfulLineageIntensity Nbar lambda0 mu0 ν pEst t) =
      ν * lambda0 * Nbar / (mu0 - lambda0) * pEst ∧
    rescueProbability P C =
      1 - Real.exp (-(ν * lambda0 * Nbar / (mu0 - lambda0) * pEst)) ∧
    (∀ (u : ℝ) (p : ℕ → ℝ) (n₁ n₂ : ℕ) (C₁ C₂ : ℝ≥0 → Ω → ℕ),
      0 < u → 0 < lambda0 → 0 < Nbar →
      u * (n₁ : ℝ) ≤ 1 → u * (n₂ : ℝ) ≤ 1 →
      p n₁ ∈ Icc 0 1 → p n₂ ∈ Icc 0 1 →
      IsRescueProcess P C₁ Nbar lambda0 mu0 (u * (n₁ : ℝ)) (p n₁) →
      IsRescueProcess P C₂ Nbar lambda0 mu0 (u * (n₂ : ℝ)) (p n₂) →
      (rescueProbability P C₁ > rescueProbability P C₂ ↔
        (n₁ : ℝ) * p n₁ > (n₂ : ℝ) * p n₂)) := by
  have hmain : ∀ (C : ℝ≥0 → Ω → ℕ) (ν pEst : ℝ), ν ∈ Icc 0 1 → pEst ∈ Icc 0 1 →
      IsRescueProcess P C Nbar lambda0 mu0 ν pEst →
      rescueProbability P C =
        1 - Real.exp (-(∫ t in Ioi (0 : ℝ),
          successfulLineageIntensity Nbar lambda0 mu0 ν pEst t)) ∧
      (∫ t in Ioi (0 : ℝ), successfulLineageIntensity Nbar lambda0 mu0 ν pEst t) =
        ν * lambda0 * Nbar / (mu0 - lambda0) * pEst ∧
      rescueProbability P C =
        1 - Real.exp (-(ν * lambda0 * Nbar / (mu0 - lambda0) * pEst)) := by
    intro C ν pEst hν hpEst hprocess
    have hval := setIntegral_intensity_Ioi Nbar lambda0 mu0 ν pEst hdecline
    have h0 := hprocess.1
    have hM := hprocess.2.1
    have hS_ae : {ω | ∃ k : ℕ, 0 < C (k : ℝ≥0) ω} =ᵐ[P]
        ⋃ k : ℕ, {ω | 0 < C (k : ℝ≥0) ω - C 0 ω} := by
      filter_upwards [h0] with ω h0ω
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k, by rw [h0ω, Nat.sub_zero]; exact hk⟩
      · rintro ⟨k, hk⟩
        exact ⟨k, by rw [h0ω, Nat.sub_zero] at hk; exact hk⟩
    have hA_ae : ∀ k : ℕ, accumulate
        (fun k : ℕ => {ω | 0 < C (k : ℝ≥0) ω - C 0 ω}) k =ᵐ[P]
        {ω | 0 < C (k : ℝ≥0) ω - C 0 ω} := by
      intro k
      filter_upwards [h0, hM] with ω h0ω hMω
      rw [mem_accumulate]
      change (∃ j ≤ k, 0 < C (j : ℝ≥0) ω - C 0 ω) ↔
        0 < C (k : ℝ≥0) ω - C 0 ω
      constructor
      · rintro ⟨j, hjk, hj⟩
        rw [h0ω, Nat.sub_zero] at hj ⊢
        have hle : (j : ℝ≥0) ≤ (k : ℝ≥0) := by exact_mod_cast hjk
        have hmono : C (j : ℝ≥0) ω ≤ C (k : ℝ≥0) ω := hMω hle
        omega
      · intro hj
        exact ⟨k, le_rfl, hj⟩
    have hμS : P.real {ω | ∃ k : ℕ, 0 < C (k : ℝ≥0) ω} =
        P.real (⋃ k : ℕ, accumulate
          (fun k : ℕ => {ω | 0 < C (k : ℝ≥0) ω - C 0 ω}) k) := by
      have h1 : P {ω | ∃ k : ℕ, 0 < C (k : ℝ≥0) ω} =
          P (⋃ k : ℕ, {ω | 0 < C (k : ℝ≥0) ω - C 0 ω}) :=
        measure_congr hS_ae
      have h2 : (⋃ k : ℕ, {ω | 0 < C (k : ℝ≥0) ω - C 0 ω}) =
          ⋃ k : ℕ, accumulate
            (fun k : ℕ => {ω | 0 < C (k : ℝ≥0) ω - C 0 ω}) k :=
        iUnion_accumulate.symm
      rw [measureReal_def, measureReal_def, h1, h2]
    have hEk : ∀ k : ℕ, P.real {ω | 0 < C (k : ℝ≥0) ω - C 0 ω} =
        1 - Real.exp (-(∫ x in Ioc (0 : ℝ) (k : ℝ),
          successfulLineageIntensity Nbar lambda0 mu0 ν pEst x)) :=
      fun k => prob_increment_pos P C Nbar lambda0 mu0 ν pEst hNbar hlambda0 hν hpEst
        hprocess k
    have hAk : ∀ k : ℕ, P.real (accumulate
        (fun k : ℕ => {ω | 0 < C (k : ℝ≥0) ω - C 0 ω}) k) =
        1 - Real.exp (-(∫ x in Ioc (0 : ℝ) (k : ℝ),
          successfulLineageIntensity Nbar lambda0 mu0 ν pEst x)) := by
      intro k
      have hμ : P (accumulate (fun k : ℕ => {ω | 0 < C (k : ℝ≥0) ω - C 0 ω}) k) =
          P {ω | 0 < C (k : ℝ≥0) ω - C 0 ω} :=
        measure_congr (hA_ae k)
      rw [measureReal_def, hμ]
      exact hEk k
    have hlim1 : Filter.Tendsto
        (fun k : ℕ => P.real (accumulate
          (fun k : ℕ => {ω | 0 < C (k : ℝ≥0) ω - C 0 ω}) k))
        Filter.atTop
        (nhds (P.real (⋃ k : ℕ, accumulate
          (fun k : ℕ => {ω | 0 < C (k : ℝ≥0) ω - C 0 ω}) k))) := by
      have h := tendsto_measure_iUnion_atTop (μ := P)
        (s := fun k : ℕ => accumulate
          (fun k : ℕ => {ω | 0 < C (k : ℝ≥0) ω - C 0 ω}) k)
        monotone_accumulate
      have hfin : P (⋃ k : ℕ, accumulate
          (fun k : ℕ => {ω | 0 < C (k : ℝ≥0) ω - C 0 ω}) k) ≠ ⊤ :=
        ne_of_lt (measure_lt_top P _)
      refine Filter.Tendsto.congr (fun k => ?_) ((ENNReal.tendsto_toReal hfin).comp h)
      simp only [Function.comp_apply, measureReal_def]
    have hInt : IntegrableOn
        (fun t => successfulLineageIntensity Nbar lambda0 mu0 ν pEst t)
        (Ioi (0 : ℝ)) :=
      integrableOn_intensity_Ioi Nbar lambda0 mu0 ν pEst hdecline
    have hmk : Filter.Tendsto (fun k : ℕ => ∫ x in Ioc (0 : ℝ) (k : ℝ),
          successfulLineageIntensity Nbar lambda0 mu0 ν pEst x)
        Filter.atTop (nhds (∫ t in Ioi (0 : ℝ),
          successfulLineageIntensity Nbar lambda0 mu0 ν pEst t)) := by
      have hlim := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hInt
        tendsto_natCast_atTop_atTop
      refine Filter.Tendsto.congr' ?_ hlim
      filter_upwards with k
      exact intervalIntegral.integral_of_le (Nat.cast_nonneg k)
    have hcont : Continuous (fun m : ℝ => 1 - Real.exp (-m)) :=
      continuous_const.sub (Real.continuous_exp.comp continuous_id.neg)
    have hlim2 : Filter.Tendsto
        (fun k : ℕ => P.real (accumulate
          (fun k : ℕ => {ω | 0 < C (k : ℝ≥0) ω - C 0 ω}) k))
        Filter.atTop (nhds (1 - Real.exp (-(∫ t in Ioi (0 : ℝ),
          successfulLineageIntensity Nbar lambda0 mu0 ν pEst t)))) := by
      have hcc := (hcont.tendsto (∫ t in Ioi (0 : ℝ),
        successfulLineageIntensity Nbar lambda0 mu0 ν pEst t)).comp hmk
      refine Filter.Tendsto.congr' ?_ hcc
      filter_upwards with k
      exact (hAk k).symm
    have hfin : P.real (⋃ k : ℕ, accumulate
        (fun k : ℕ => {ω | 0 < C (k : ℝ≥0) ω - C 0 ω}) k) =
        1 - Real.exp (-(∫ t in Ioi (0 : ℝ),
          successfulLineageIntensity Nbar lambda0 mu0 ν pEst t)) :=
      tendsto_nhds_unique hlim1 hlim2
    have hprob : rescueProbability P C =
        1 - Real.exp (-(∫ t in Ioi (0 : ℝ),
          successfulLineageIntensity Nbar lambda0 mu0 ν pEst t)) := by
      unfold rescueProbability
      rw [hμS]
      exact hfin
    exact ⟨hprob, hval, by rw [hprob, hval]⟩
  obtain ⟨hprob, hval, hclosed⟩ := hmain C ν pEst hν hpEst hprocess
  refine ⟨hprob, hval, hclosed, ?_⟩
  intro u p n₁ n₂ C₁ C₂ hu hlam hNbar hn1 hn2 hp1 hp2 hproc1 hproc2
  have hν1 : u * (n₁ : ℝ) ∈ Icc 0 1 :=
    mem_Icc.mpr ⟨mul_nonneg (le_of_lt hu) (Nat.cast_nonneg n₁), hn1⟩
  have hν2 : u * (n₂ : ℝ) ∈ Icc 0 1 :=
    mem_Icc.mpr ⟨mul_nonneg (le_of_lt hu) (Nat.cast_nonneg n₂), hn2⟩
  have h1 := (hmain C₁ (u * (n₁ : ℝ)) (p n₁) hν1 hp1 hproc1).2.2
  have h2 := (hmain C₂ (u * (n₂ : ℝ)) (p n₂) hν2 hp2 hproc2).2.2
  have hK : 0 < u * lambda0 * Nbar / (mu0 - lambda0) :=
    div_pos (mul_pos (mul_pos hu hlam) hNbar) (sub_pos.mpr hdecline)
  have e1 : (u * (n₁ : ℝ)) * lambda0 * Nbar / (mu0 - lambda0) * p n₁ =
      (u * lambda0 * Nbar / (mu0 - lambda0)) * ((n₁ : ℝ) * p n₁) := by ring
  have e2 : (u * (n₂ : ℝ)) * lambda0 * Nbar / (mu0 - lambda0) * p n₂ =
      (u * lambda0 * Nbar / (mu0 - lambda0)) * ((n₂ : ℝ) * p n₂) := by ring
  rw [h1, h2, e1, e2]
  simp only [gt_iff_lt]
  rw [sub_lt_sub_iff_left, Real.exp_lt_exp, neg_lt_neg_iff]
  constructor
  · intro h
    by_contra hcon
    have hle := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hK.le
    linarith
  · intro h
    exact mul_lt_mul_of_pos_left h hK

end WantedExt.Biology.DeNovoEvolutionaryRescueWanted
