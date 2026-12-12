/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.TwoVariantLogistic
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Tests for two-variant logistic replacement and the selection coefficient

Concrete corollaries of
`WantedExt.Biology.TwoVariantLogisticWanted.two_variant_logistic_replacement`, with most
tests at `N_D = 1`, `N_G = 2`, `r = 1`, `s = 1 / 2`: frequency bounds and values, the log-odds,
recentering, identification of `r * s`, recovery of `s`, interval projection, the
Euler–Lotka renewal equation on a fixed generation interval, the exponential and
fixed-interval reproduction numbers, a single Bernoulli genotype sample, and a paired
two-sample Bernoulli observation with its regression log-likelihood. Identification is
tested for arbitrary rates `r s r' s'`, and recovery of `s` is also tested at `r = 2`,
`s = 1 / 4`.
-/

namespace DomainsTest.Biology.TwoVariantLogistic

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.TwoVariantLogisticWanted
open MathlibExt.Biology.Dynamics.Logistic
open MathlibExt.Biology.Epidemiology.EulerLotka

/-- The replacement theorem at `N_D = 1`, `N_G = 2`, with the universe pinned to `0`. -/
private abbrev thm12 (r s : ℝ) (hD : 0 < (1 : ℝ)) (hG : 0 < (2 : ℝ)) :=
  two_variant_logistic_replacement.{0} 1 2 r s hD hG

/-- At `N_D = 1`, `N_G = 2`, `r = 1`, `s = 1 / 2`, frequencies lie strictly between zero
and one at every time. -/
theorem freq_bounds (t : ℝ) :
    0 < derivedFrequency 1 2 1 (1 / 2) t ∧ derivedFrequency 1 2 1 (1 / 2) t < 1 := by
  have hA := (thm12 1 (1 / 2) zero_lt_one two_pos).1 t
  exact ⟨hA.1, hA.2.1⟩

/-- At time zero the frequency is the initial share `2 / 3`. -/
theorem freq_at_zero : derivedFrequency 1 2 1 (1 / 2) 0 = 2 / 3 := by
  have hA := (thm12 1 (1 / 2) zero_lt_one two_pos).1 0
  have hlog := hA.2.2.2.1
  rw [show (1 : ℝ) * (1 / 2) = 1 / 2 by norm_num,
    show (2 : ℝ) / (2 + 1) = 2 / 3 by norm_num] at hlog
  rwa [logistic_zero _ one_ne_zero] at hlog

/-- The log-odds at time one equal `log 2 + 1 / 2`. -/
theorem logodds_at_one :
    Real.log (derivedFrequency 1 2 1 (1 / 2) 1 / (1 - derivedFrequency 1 2 1 (1 / 2) 1)) =
      Real.log 2 + 1 / 2 := by
  have hA := (thm12 1 (1 / 2) zero_lt_one two_pos).1 1
  have h := hA.2.2.2.2.1
  rwa [div_one, show (1 : ℝ) * (1 / 2) * 1 = 1 / 2 by norm_num] at h

/-- The frequency is the sigmoid of `log 2 + t / 2` at every time. -/
theorem sigmoid_form (t : ℝ) :
    derivedFrequency 1 2 1 (1 / 2) t = Real.sigmoid (Real.log 2 + (1 / 2) * t) := by
  have hA := (thm12 1 (1 / 2) zero_lt_one two_pos).1 t
  have h := hA.2.2.2.2.2
  rw [div_one] at h
  have harg : Real.log 2 + (1 : ℝ) * (1 / 2) * t = Real.log 2 + (1 / 2) * t := by ring
  rwa [harg] at h

/-- Recentering at time zero: the frequency at time two is the logistic curve with
intercept `f 0` evaluated at time two. -/
theorem recenter_example :
    derivedFrequency 1 2 1 (1 / 2) 2 =
      logistic (1 / 2) 1 (derivedFrequency 1 2 1 (1 / 2) 0) 2 := by
  have hB := (thm12 1 (1 / 2) zero_lt_one two_pos).2.1 0 2
  rwa [show (1 : ℝ) * (1 / 2) = 1 / 2 by norm_num, sub_zero] at hB

/-- Frequency trajectories at `N_D = 1`, `N_G = 2` identify the product `r * s`. -/
theorem identify_example (r s r' s' : ℝ) :
    derivedFrequency 1 2 r s = derivedFrequency 1 2 r' s' ↔ r * s = r' * s' :=
  (thm12 r s zero_lt_one two_pos).2.2.2.1 r' s'

/-- A distinct pair gives the same trajectory as `(r, s) = (1, 1 / 2)`. -/
theorem nonidentify_witness :
    ∃ r' s' : ℝ, (r' ≠ 1 ∨ s' ≠ 1 / 2) ∧
      derivedFrequency 1 2 1 (1 / 2) = derivedFrequency 1 2 r' s' :=
  (thm12 1 (1 / 2) zero_lt_one two_pos).2.2.2.2.1

/-- With `r = 1`, a rate `ρ = 1 / 2` recovers `s = 1 / 2`. -/
theorem selection_from_rate : ((1 / 2 : ℝ) = 1 * (1 / 2) ↔ (1 / 2 : ℝ) = (1 / 2) / 1) :=
  (thm12 1 (1 / 2) zero_lt_one two_pos).2.2.2.2.2.1 one_ne_zero (1 / 2)

/-- With `r = 2`, a rate `ρ = 1 / 2` recovers `s = 1 / 4`. -/
theorem selection_from_rate_external : ((1 / 2 : ℝ) = 2 * (1 / 4) ↔ (1 / 4 : ℝ) = (1 / 2) / 2) :=
  (thm12 2 (1 / 4) zero_lt_one two_pos).2.2.2.2.2.1 two_ne_zero (1 / 2)

/-- With `Iρ = {1}` and `Ir = {2}`, the compatible selection coefficient is `1 / 2`. -/
theorem interval_example :
    {s' : ℝ | ∃ r' ∈ ({2} : Set ℝ), r' ≠ 0 ∧ r' * s' ∈ ({1} : Set ℝ)} = {(1 / 2 : ℝ)} := by
  have hG := (thm12 1 (1 / 2) zero_lt_one two_pos).2.2.2.2.2.2.1 ({1} : Set ℝ) ({2} : Set ℝ)
  rw [hG]
  ext s'
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ρ', rfl, r', rfl, -, hs'⟩
    exact hs'
  · intro hs'
    exact ⟨1, rfl, 2, rfl, two_ne_zero, hs'⟩

/-- With a fixed generation interval of two and growth rate one, the renewal equation holds
exactly for `R = exp 2`. -/
theorem renewal_dirac_example (R : ℝ) :
    ((∀ t : ℝ, Real.exp (1 * t) = R * ∫ a, Real.exp (1 * (t - a)) ∂Measure.dirac 2) ↔
      R = Real.exp 2) := by
  have hH := (thm12 1 (1 / 2) zero_lt_one two_pos).2.2.2.2.2.2.2.1
    (Measure.dirac 2) R (integrable_dirac (by simp))
  have hI := (thm12 1 (1 / 2) zero_lt_one two_pos).2.2.2.2.2.2.2.2
    2 two_pos (by norm_num)
  have hR := hI.2.2.2.1
  rw [show (1 : ℝ) * 2 = 2 by norm_num] at hR
  rwa [hR] at hH

/-- At `τ = 1`, `r = 1`, the exponential interval gives `R = 2` while the fixed interval
gives `R = exp 1`, so the two conversions differ. -/
theorem exp_dirac_differ :
    reproductionNumber (expMeasure (1 : ℝ)⁻¹) 1 = 2 ∧
    reproductionNumber (Measure.dirac (1 : ℝ)) 1 = Real.exp 1 ∧
    reproductionNumber (expMeasure (1 : ℝ)⁻¹) 1 ≠
      reproductionNumber (Measure.dirac (1 : ℝ)) 1 := by
  have hI := (thm12 1 (1 / 2) zero_lt_one two_pos).2.2.2.2.2.2.2.2
    1 zero_lt_one (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have h := hI.2.2.1
    rwa [show (1 : ℝ) + 1 * 1 = 2 by norm_num] at h
  · have h := hI.2.2.2.1
    rwa [show (1 : ℝ) * 1 = 1 by norm_num] at h
  · exact hI.2.2.2.2 one_ne_zero

/-- Bernoulli law on `Bool` with success probability `2 / 3`, for the single-sample test. -/
private noncomputable abbrev testMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨(2 / 3 : ℝ), by norm_num, by norm_num⟩

/-- A single Bernoulli genotype sample at time zero: the observation probability is
positive and its log is `log (f 0)`. -/
theorem bernoulli_single_sample :
    0 < testMeasure.real {true} ∧
    Real.log (testMeasure.real {true}) =
      Real.log (derivedFrequency 1 2 1 (1 / 2) 0) := by
  have hμ : testMeasure.real {true} = 2 / 3 := by
    rw [measureReal_def, testMeasure, bernoulliMeasure_apply _ (measurableSet_singleton _)]
    simp [ENNReal.coe_toReal]
  have hMeas : ∀ i : Fin 1, Measurable ((fun _ : Fin 1 => fun ω : Bool => ω) i) :=
    fun i => measurable_id
  have hIndep : iIndepFun (fun _ : Fin 1 => fun ω : Bool => ω) testMeasure :=
    iIndepFun.of_subsingleton
  have hSample : ∀ i : Fin 1, testMeasure.real {ω | (fun _ : Fin 1 => fun ω : Bool => ω) i ω = true} =
      derivedFrequency 1 2 1 (1 / 2) ((fun _ : Fin 1 => (0 : ℝ)) i) := by
    intro i
    have hset : {ω : Bool | (fun _ : Fin 1 => fun ω : Bool => ω) i ω = true} = {true} := by
      ext ω
      simp
    rw [hset, hμ]
    have hbeta : (fun _ : Fin 1 => (0 : ℝ)) i = 0 := rfl
    rw [hbeta]
    exact freq_at_zero.symm
  have hC := (thm12 1 (1 / 2) zero_lt_one two_pos).2.2.1
    testMeasure 1 (fun _ => 0) (fun _ ω => ω) hMeas hIndep hSample (fun _ => true)
  have hJ : {ω : Bool | ∀ i : Fin 1, (fun _ : Fin 1 => fun ω : Bool => ω) i ω = true} =
      {true} := by
    ext ω
    simp
  rw [hJ] at hC
  have hsum : (∑ i : Fin 1, ((if (fun _ : Fin 1 => true) i then (1 : ℝ) else 0) *
      Real.log (derivedFrequency 1 2 1 (1 / 2) ((fun _ : Fin 1 => (0 : ℝ)) i)) +
      (1 - (if (fun _ : Fin 1 => true) i then (1 : ℝ) else 0)) *
        Real.log (1 - derivedFrequency 1 2 1 (1 / 2) ((fun _ : Fin 1 => (0 : ℝ)) i)))) =
      Real.log (derivedFrequency 1 2 1 (1 / 2) 0) := by
    rw [Fin.sum_univ_one]
    simp
  refine ⟨hC.1, ?_⟩
  have hlog := hC.2.1
  rw [hsum] at hlog
  exact hlog

/-- Bernoulli law on `Bool` with success probability `f 0`, for the two-sample test. -/
private noncomputable abbrev bernZero : Measure Bool :=
  bernoulliMeasure true false ⟨derivedFrequency 1 2 1 (1 / 2) 0,
    (freq_bounds 0).1.le, (freq_bounds 0).2.le⟩

/-- Bernoulli law on `Bool` with success probability `f 1`, for the two-sample test. -/
private noncomputable abbrev bernOne : Measure Bool :=
  bernoulliMeasure true false ⟨derivedFrequency 1 2 1 (1 / 2) 1,
    (freq_bounds 1).1.le, (freq_bounds 1).2.le⟩

/-- The two Bernoulli laws, indexed by sample, whose product `Measure.pi bernPair` models the two-sample test. -/
private noncomputable abbrev bernPair : Fin 2 → Measure Bool := ![bernZero, bernOne]

/-- Evaluation maps on `Fin 2 → Bool`, for the two-sample test. -/
private abbrev evalPair : Fin 2 → (Fin 2 → Bool) → Bool := fun i ω => ω i

/-- Two independent Bernoulli genotype samples at distinct times zero and one, observing
one derived and one wild-type genotype: the joint observation probability is positive,
its log is the Bernoulli sum, and it equals the logistic-regression log-likelihood
recentered at time zero. -/
theorem bernoulli_two_samples :
    0 < (Measure.pi bernPair).real {ω | ∀ i, ω i = ![true, false] i} ∧
    Real.log ((Measure.pi bernPair).real {ω | ∀ i, ω i = ![true, false] i}) =
      Real.log (derivedFrequency 1 2 1 (1 / 2) 0) +
        Real.log (1 - derivedFrequency 1 2 1 (1 / 2) 1) ∧
    Real.log ((Measure.pi bernPair).real {ω | ∀ i, ω i = ![true, false] i}) =
      regressionLogLikelihood (1 * (1 / 2))
        (Real.log (derivedFrequency 1 2 1 (1 / 2) 0 /
          (1 - derivedFrequency 1 2 1 (1 / 2) 0)))
        (fun i => ![0, 1] i - 0) ![true, false] := by
  have hprob : ∀ i : Fin 2, IsProbabilityMeasure (bernPair i) := by
    intro i
    fin_cases i
    · change IsProbabilityMeasure bernZero
      infer_instance
    · change IsProbabilityMeasure bernOne
      infer_instance
  have hMeas : ∀ i : Fin 2, Measurable (evalPair i) :=
    fun i => measurable_pi_apply i
  have hIndep : iIndepFun evalPair (Measure.pi bernPair) :=
    iIndepFun_pi (fun _ => aemeasurable_id)
  have hSample : ∀ i : Fin 2, (Measure.pi bernPair).real
      {ω | evalPair i ω = true} =
      derivedFrequency 1 2 1 (1 / 2) (![0, 1] i) := by
    intro i
    have hpres : MeasurePreserving (Function.eval i) (Measure.pi bernPair) (bernPair i) :=
      measurePreserving_eval bernPair i
    have hμ : (Measure.pi bernPair) {ω | evalPair i ω = true} =
        (bernPair i) {true} := by
      have hset : {ω : Fin 2 → Bool | evalPair i ω = true} =
          (Function.eval i : (Fin 2 → Bool) → Bool) ⁻¹' {true} := by
        ext ω
        simp [Function.eval, evalPair]
      rw [hset, ← Measure.map_apply hpres.measurable (measurableSet_singleton true),
        hpres.map_eq]
    have hμreal : (Measure.pi bernPair).real
        {ω | evalPair i ω = true} =
        (bernPair i).real {true} := by
      simp only [measureReal_def, hμ]
    rw [hμreal]
    fin_cases i
    · change (bernZero).real {true} = derivedFrequency 1 2 1 (1 / 2) 0
      exact bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _)
        (by simp) (by simp)
    · change (bernOne).real {true} = derivedFrequency 1 2 1 (1 / 2) 1
      exact bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _)
        (by simp) (by simp)
  have hC := (thm12 1 (1 / 2) zero_lt_one two_pos).2.2.1
    (Measure.pi bernPair) 2 ![0, 1] evalPair hMeas hIndep hSample ![true, false]
  have hsum : (∑ i : Fin 2, ((if ![true, false] i then (1 : ℝ) else 0) *
      Real.log (derivedFrequency 1 2 1 (1 / 2) (![0, 1] i)) +
      (1 - (if ![true, false] i then (1 : ℝ) else 0)) *
        Real.log (1 - derivedFrequency 1 2 1 (1 / 2) (![0, 1] i)))) =
      Real.log (derivedFrequency 1 2 1 (1 / 2) 0) +
        Real.log (1 - derivedFrequency 1 2 1 (1 / 2) 1) := by
    rw [Fin.sum_univ_two]
    simp
  refine ⟨hC.1, ?_, ?_⟩
  · have hlog := hC.2.1
    rw [hsum] at hlog
    exact hlog
  · exact hC.2.2 0

end DomainsTest.Biology.TwoVariantLogistic
