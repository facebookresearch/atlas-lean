/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.OneToOneTransmission
import Mathlib.Tactic.NormNum

/-!
# Five one-to-one transmission trials

`DomainsTest.Biology.Epidemiology.OneToOneTransmission.five_trials` specializes the
transmission result to five trials with infection rate two. It checks the mixed count
probability, the unique zero, mixed and all-success estimates, both limits at infinity,
confidence coverage at level `1 / 20`, the interval equivalence and endpoint conventions,
and the unique probability corresponding to reproduction number two.
-/

open MeasureTheory ProbabilityTheory Filter Set
open WantedExt.Biology.OneToOneTransmissionWanted
open MathlibExt.Probability.Statistics.ExactTests
open scoped ENNReal Topology

namespace DomainsTest.Biology.Epidemiology.OneToOneTransmission

private theorem five_trials {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (infection recovery : Fin 5 → Ω → ℝ)
    (hInfection : ∀ i, HasLaw (infection i) (expMeasure 2) μ)
    (hRecovery : ∀ i, HasLaw (recovery i) (expMeasure 1) μ)
    (hClocks : ∀ i, IndepFun (infection i) (recovery i) μ)
    (hPairs : iIndepFun (fun i ω => (infection i ω, recovery i ω)) μ) :
    (∀ i, μ.real {ω | infection i ω < recovery i ω} = 2 / 3) ∧
    μ.real {ω | transmissionCount 5 infection recovery ω = 2} = 40 / 243 ∧
    (∀ r : ℝ≥0∞, ((∀ r', reproductionLikelihood 5 0 r' ≤ reproductionLikelihood 5 0 r) ↔
      r = 0)) ∧
    (∀ r : ℝ≥0∞, ((∀ r', reproductionLikelihood 5 2 r' ≤ reproductionLikelihood 5 2 r) ↔
      r = ENNReal.ofReal (2 / 3))) ∧
    (∀ r : ℝ≥0∞, ((∀ r', reproductionLikelihood 5 5 r' ≤ reproductionLikelihood 5 5 r) ↔
      r = ⊤)) ∧
    Tendsto (fun r : ℝ => reproductionLikelihood 5 2 (ENNReal.ofReal r)) atTop (𝓝 0) ∧
    Tendsto (fun r : ℝ => reproductionLikelihood 5 5 (ENNReal.ofReal r)) atTop (𝓝 1) ∧
    (19 / 20 ≤ μ.real {ω |
      reproductionNumber ⟨_, clopperPearsonLower_mem_Icc 5
        (transmissionCount 5 infection recovery ω) (1 / 20)⟩ ≤ ENNReal.ofReal 2 ∧
      ENNReal.ofReal 2 ≤ reproductionNumber ⟨_, clopperPearsonUpper_mem_Icc 5
        (transmissionCount 5 infection recovery ω) (1 / 20)⟩}) ∧
    (reproductionNumber ⟨_, clopperPearsonLower_mem_Icc 5 0 (1 / 20)⟩ = 0) ∧
    (reproductionNumber ⟨_, clopperPearsonLower_mem_Icc 5 2 (1 / 20)⟩ ≠ 0) ∧
    (reproductionNumber ⟨_, clopperPearsonUpper_mem_Icc 5 2 (1 / 20)⟩ < ⊤) ∧
    (reproductionNumber ⟨_, clopperPearsonLower_mem_Icc 5 5 (1 / 20)⟩ < ⊤) ∧
    (reproductionNumber ⟨_, clopperPearsonUpper_mem_Icc 5 5 (1 / 20)⟩ = ⊤) ∧
    ((clopperPearsonLower 5 2 (1 / 20) ≤ (3 / 4 : ℝ) ∧
      (3 / 4 : ℝ) ≤ clopperPearsonUpper 5 2 (1 / 20)) ↔
      (reproductionNumber ⟨_, clopperPearsonLower_mem_Icc 5 2 (1 / 20)⟩ ≤
        reproductionNumber ⟨3 / 4, by norm_num⟩ ∧
      reproductionNumber ⟨3 / 4, by norm_num⟩ ≤
        reproductionNumber ⟨_, clopperPearsonUpper_mem_Icc 5 2 (1 / 20)⟩)) ∧
    (∃! p : unitInterval, reproductionNumber p = ENNReal.ofReal 2) := by
  obtain ⟨q, _, hProb, hq, _, _, hMass, _, hBij, hMLE, hCI⟩ :=
    reproductionNumber_from_oneToOne_trials μ 5 (by norm_num) 2 (by norm_num)
      infection recovery hInfection hRecovery hClocks hPairs
  have hq' : (q : ℝ) = 2 / 3 := by norm_num at hq ⊢; exact hq
  obtain ⟨p0, _, _, hr0, hMax0, _⟩ := hMLE 0 (by norm_num)
  obtain ⟨p2, _, _, hr2, hMax2, hLim2⟩ := hMLE 2 (by norm_num)
  obtain ⟨p5, _, _, hr5, hMax5, hLim5⟩ := hMLE 5 (by norm_num)
  have hr0' : reproductionNumber p0 = 0 := by norm_num at hr0; exact hr0
  have hr2' : reproductionNumber p2 = ENNReal.ofReal (2 / 3) := by norm_num at hr2 ⊢; exact hr2
  have hr5' : reproductionNumber p5 = ⊤ := by norm_num at hr5; exact hr5
  obtain ⟨hBounds, hCoverage, hEnds⟩ := hCI (1 / 20) (by norm_num) (by norm_num)
  have hEnds0 := hEnds 0 (by norm_num)
  have hEnds2 := hEnds 2 (by norm_num)
  have hEnds5 := hEnds 5 (by norm_num)
  refine ⟨fun i => (hProb i).trans hq', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hEnds5.1, hEnds5.2.2.mpr rfl, hBounds 2 (by norm_num) ⟨3 / 4, by norm_num⟩, ?_⟩
  · have h := (hMass 2 (by norm_num)).1
    norm_num [hq', Nat.choose] at h ⊢
    exact h
  · simpa only [hr0'] using hMax0
  · simpa only [hr2'] using hMax2
  · simpa only [hr5'] using hMax5
  · simpa only [reproductionLikelihood, ite_true, ite_false, show (2 : ℕ) ≠ 5 by norm_num]
      using hLim2
  · simpa only [reproductionLikelihood, ite_true] using hLim5
  · norm_num at hCoverage ⊢
    exact hCoverage
  · exact hEnds0.2.1.mpr rfl
  · intro h
    norm_num at hEnds2
    exact hEnds2.2.1 h
  · exact lt_top_iff_ne_top.mpr fun h => by
      have := hEnds2.2.2.mp h
      norm_num at this
  · obtain ⟨p, hp⟩ := hBij.surjective (ENNReal.ofReal 2)
    exact ⟨p, hp, fun p' hp' => hBij.injective (hp'.trans hp.symm)⟩

end DomainsTest.Biology.Epidemiology.OneToOneTransmission
