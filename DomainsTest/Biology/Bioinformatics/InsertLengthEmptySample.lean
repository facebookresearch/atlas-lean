/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Bioinformatics.InsertLengthEmptySample
import DomainsTest.Biology.ComputationalBiology.InsertLengthIndelDetection
import Batteries.Tactic.Lint

/-!
# Empty-sample interval tests

The coordinates are independent Gaussian lengths of standard deviation two, not degenerate
lengths. Only the count is degenerate. With no spanning inserts all three intervals containing
zero have probability one, unlike the conventional sampling coefficients. A lower cutoff above
zero excludes the empty sample, while an interval reduced to the endpoint zero includes it.
-/

open MeasureTheory ProbabilityTheory Set
open Domains.Biology.ComputationalBiology.InsertLengthIndelDetection
open Domains.Biology.Bioinformatics.InsertLength
open DomainsTest.Biology.ComputationalBiology.InsertLengthIndelDetection (isNullModel_infinitePi)

/-- Product law of independent Gaussian lengths with mean zero and variance four.

Sources: Wendl and Wilson (2009), Theorem 1; this choice of parameters is a test case. -/
private noncomputable abbrev lengths := Measure.infinitePi fun _ : ℕ => gaussianReal 0 4

private theorem countLaw : HasLaw (fun _ : ℕ → ℝ => (0 : ℕ)) (poissonMeasure 0) lengths := by
  refine ⟨measurable_const.aemeasurable, ?_⟩
  rw [Measure.map_const, measure_univ, one_smul]
  apply Measure.ext_of_singleton
  intro k
  rcases k with _ | k
  · simp [poissonMeasure_singleton]
  · simp [poissonMeasure_singleton, indicator]

-- Concrete counterexample in a Gaussian null model: both sides accept the empty mean, while
-- substituting zero in the one-tailed sampling function gives one half.
example : IsNullModel lengths (fun _ => 0) (fun i ω => ω i) 0 2 ∧
    lengths.real {ω | meanLength (fun _ => 0) (fun i x => x i) ω ≤ 3} = 1 ∧
    lengths.real {ω | -3 ≤ meanLength (fun _ => 0) (fun i x => x i) ω} = 1 ∧
    samplingProbOneTailed 2 3 0 = 1 / 2 := by
  refine ⟨isNullModel_infinitePi,
    ?_, ?_, samplingProbOneTailed_zero ..⟩ <;> norm_num [meanLength]

-- At zero radius the two-tailed coefficient at k = 0 is zero, yet the closed singleton
-- interval contains the empty mean. Exercise the production correction at that endpoint.
example : lengths.real {ω | meanLength (fun _ => 0) (fun i x => x i) ω ∈ Icc (0 : ℝ) 0} =
    confidenceProbTwoTailed 0 2 0 + 1 := by
  have h := isNullModel_infinitePi
  simpa [poissonMeasure_real_singleton] using
    prob_meanLength_mem_Icc_corrected h (by norm_num) (δ := 0) (by norm_num) countLaw

-- With positive radius, zero is below the upper cutoff and above the lower cutoff. With a
-- lower cutoff above zero, the one-tailed correction instead subtracts half of the mass.
example : lengths.real {ω | meanLength (fun _ => 0) (fun i x => x i) ω ≤ 1} =
    confidenceProbOneTailed 0 2 1 + 1 / 2 := by
  have e := prob_meanLength_le_corrected isNullModel_infinitePi (by norm_num) 1 countLaw
  norm_num [poissonMeasure_real_singleton] at e ⊢
  exact e

-- At positive Poisson rate the mass at zero is exp(-1). With mean 2 and radius 1 the
-- insertion interval [1, ∞) excludes zero, so its correction has the opposite sign.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Ω → ℕ} {L : ℕ → Ω → ℝ} (h : IsNullModel P K L 2 1)
    (hr : HasLaw K (poissonMeasure 1) P) :
    P.real {ω | 1 ≤ meanLength K L ω} = confidenceProbOneTailed 1 1 1 - Real.exp (-1) / 2 := by
  have e := prob_le_meanLength_corrected h (by norm_num) 1 hr
  norm_num [poissonMeasure_real_singleton] at e
  linarith

-- A cutoff just above the empty mean and a cutoff at the empty mean have opposite outcomes.
example : lengths.real {ω | 1 ≤ meanLength (fun _ => 0) (fun i x => x i) ω} = 0 ∧
    lengths.real {ω | 0 ≤ meanLength (fun _ => 0) (fun i x => x i) ω} = 1 := by
  norm_num [meanLength]

#lint only unusedArguments in Domains.Biology.ComputationalBiology.InsertLengthIndelDetection
#lint only unusedArguments in Domains.Biology.Bioinformatics.InsertLengthEmptySample
#print axioms measurable_meanLength
#print axioms hasLaw_meanLength_zeroSpanners
#print axioms zeroSpanners_oneTailed_ne_half
#print axioms prob_meanLength_le_corrected
#print axioms prob_le_meanLength_corrected
#print axioms prob_meanLength_mem_Icc_corrected
