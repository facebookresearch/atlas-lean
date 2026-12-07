/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ProfileLikelihoodPrediction
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for full-likelihood coverage transfer

A two-point data law and a varying likelihood with singleton confidence sets
exercise equal coverage, strict improvement under a noninjective prediction,
and nonemptiness for a positive threshold parameter with excluded parameters.

Source: M. J. Simpson and O. J. Maclaren, "Making predictions using poorly
identified mathematical models", Bulletin of Mathematical Biology (2024),
https://doi.org/10.1007/s11538-024-01294-0, PMCID PMC11129983
(Section 1, equations (8)–(10) and Sections 2.2–2.3).
-/

namespace DomainsTest.Biology.ProfileLikelihoodPrediction

open MeasureTheory WantedExt.Biology.ProfileLikelihoodPredictionWanted

local instance : MeasurableSpace Bool := ⊤

private noncomputable def law : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac false + (1 / 2 : ENNReal) • Measure.dirac true

private lemma law_probability : IsProbabilityMeasure law := by
  constructor
  norm_num [ENNReal.inv_two_add_inv_two, law]

private def logLik (th : Bool × Bool) (y : Bool) : ℝ :=
  if th = (y, false) then 0 else -2

private lemma logLik_nonpos (th : Bool × Bool) (y : Bool) : logLik th y ≤ 0 := by
  unfold logLik
  split_ifs <;> norm_num

private lemma likelihood_sup (y : Bool) :
    sSup (Set.range (fun th => logLik th y)) = 0 := by
  have hbounded : BddAbove (Set.range (fun th => logLik th y)) :=
    ⟨0, by rintro _ ⟨th, rfl⟩; exact logLik_nonpos th y⟩
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨th, rfl⟩
    exact logLik_nonpos th y
  · exact le_csSup hbounded ⟨(y, false), by simp [logLik]⟩

private lemma confidence_eq (y : Bool) :
    confSet logLik y (likThreshold 2) = {(y, false)} := by
  ext th
  change (-2 : ℝ) / 2 ≤ logLik th y - sSup (Set.range (fun th => logLik th y)) ↔
    th = (y, false)
  rw [likelihood_sup, sub_zero]
  by_cases h : th = (y, false) <;> norm_num [logLik, h]

private lemma prediction_eq {α : Type*} (y : Bool) (f : (Bool × Bool) → α) :
    predSet logLik y (likThreshold 2) f = {f (y, false)} := by
  simp [predSet, confidence_eq]

example :
    law {y | (false : Bool) ∈ predSet logLik y (likThreshold 2) Prod.fst} ≥
      law {y | (false, false) ∈ confSet logLik y (likThreshold 2)} ∧
    law {y | (false : Bool) ∈ predSet logLik y (likThreshold 2) Prod.fst} = 1 / 2 := by
  refine ⟨(coverage_transfer (fun _ => law) (fun _ => law_probability)
    logLik Prod.fst 2 (false, false)).1, ?_⟩
  norm_num [ENNReal.inv_two_add_inv_two, law, prediction_eq]

example :
    law {y | (false : Bool) ∈ predSet logLik y (likThreshold 2) Prod.snd} ≥
      law {y | (false, false) ∈ confSet logLik y (likThreshold 2)} ∧
    law {y | (false, false) ∈ confSet logLik y (likThreshold 2)} = 1 / 2 ∧
    law {y | (false : Bool) ∈ predSet logLik y (likThreshold 2) Prod.snd} = 1 := by
  refine ⟨(coverage_transfer (fun _ => law) (fun _ => law_probability)
    logLik Prod.snd 2 (false, false)).1, ?_, ?_⟩
  · norm_num [ENNReal.inv_two_add_inv_two, law, confidence_eq]
  · norm_num [ENNReal.inv_two_add_inv_two, law, prediction_eq]

example (y : Bool) :
    (predSet logLik y (likThreshold 2) Prod.fst).Nonempty ∧
    (y, true) ∉ confSet logLik y (likThreshold 2) := by
  refine ⟨(coverage_transfer (fun _ => law) (fun _ => law_probability)
    logLik Prod.fst 2 (false, false)).2 y
    ⟨0, by rintro _ ⟨th, rfl⟩; exact logLik_nonpos th y⟩
    (by norm_num) ⟨(y, false), ?_⟩, ?_⟩
  · intro th
    simpa [logLik] using logLik_nonpos th y
  · simp [confidence_eq]

end DomainsTest.Biology.ProfileLikelihoodPrediction
