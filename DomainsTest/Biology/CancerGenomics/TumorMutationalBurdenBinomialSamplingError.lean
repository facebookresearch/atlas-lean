/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.TumorMutationalBurdenBinomialSamplingError
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Tests for binomial tumor mutational burden sampling error

These examples apply
`Domains.Biology.CancerGenomics.TumorMutationalBurdenBinomialSamplingError.binomial_sampling_error` to four trials with
success probability one half, giving positive variance and coefficient of variation one half,
and to success probability one, giving zero variance. They check count probabilities,
expectation, both coefficient-of-variation formulas and both relative-error bounds.
`DomainsTest.Biology.CancerGenomics.TumorMutationalBurdenBinomialSamplingError.halfProbability`
is the unit-interval parameter used for the positive-variance examples.

## Main results

* `DomainsTest.Biology.CancerGenomics.TumorMutationalBurdenBinomialSamplingError.balanced_panel`
  checks all six conclusions for a panel with four trials and success probability one half.

## References

* Z. R. Chalmers et al., "Analysis of 100,000 human cancer genomes reveals the landscape
  of tumor mutational burden", Genome Medicine 9 (2017), 34, Methods, "WES analysis of TCGA data"
  and "Tumor mutational burden", https://doi.org/10.1186/s13073-017-0424-2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace DomainsTest.Biology.CancerGenomics.TumorMutationalBurdenBinomialSamplingError

private noncomputable def halfProbability : I := ⟨1 / 2, by constructor <;> norm_num⟩

/-- `DomainsTest.Biology.CancerGenomics.TumorMutationalBurdenBinomialSamplingError.balanced_panel`
checks the exact formulas and approximation bounds on a panel with positive variance. -/
public theorem balanced_panel :
    let p : I := ⟨1 / 2, by constructor <;> norm_num⟩
    let P := Bin(ℝ, 4, p)
    let tmb := fun x : ℝ => x / (4 / 10 ^ 6)
    let v := Var[tmb; P]
    let cv := Real.sqrt v / 500000
    P.real {x | x = (2 : ℝ)} = 3 / 8 ∧
    (∫ x, tmb x ∂P) = 500000 ∧
    v = 62500000000 ∧
    cv = Real.sqrt (1 / 4) ∧
    cv = Real.sqrt (1 / 2) / Real.sqrt 2 ∧
    (|v / (500000 / (4 / 10 ^ 6)) - 1| ≤ 1 / 2 ∧
      |cv / (1 / Real.sqrt 2) - 1| ≤ 1 / 2) := by
  have h := Domains.Biology.CancerGenomics.TumorMutationalBurdenBinomialSamplingError.binomial_sampling_error
    Bin(ℝ, 4, halfProbability) id 4 500000 (4 / 10 ^ 6) halfProbability
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [halfProbability]) HasLaw.id
  dsimp only [halfProbability] at h ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hprob := h.1 2
    norm_num [MathlibExt.Biology.CancerGenomics.DetectionPower.binomPmf, Nat.choose] at hprob
    exact hprob
  · simpa using h.2.1
  · norm_num at h ⊢
    exact h.2.2.1
  · convert h.2.2.2.1 using 1 <;> norm_num
  · convert h.2.2.2.2.1 using 1 <;> norm_num
  · convert h.2.2.2.2.2 (1 / 2) (by norm_num) (by norm_num) using 1 <;> norm_num

example :
    Real.sqrt (Var[fun x : ℝ => x / (4 / 10 ^ 6); Bin(ℝ, 4, halfProbability)]) /
      500000 = 1 / 2 := by
  have h := Domains.Biology.CancerGenomics.TumorMutationalBurdenBinomialSamplingError.binomial_sampling_error
    Bin(ℝ, 4, halfProbability) id 4 500000 (4 / 10 ^ 6) halfProbability
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [halfProbability]) HasLaw.id
  convert h.2.2.2.1 using 1 <;> norm_num

example :
    let P := Bin(ℝ, 4, (1 : I))
    let tmb := fun x : ℝ => x / (4 / 10 ^ 6)
    let v := Var[tmb; P]
    let cv := Real.sqrt v / 1000000
    P.real {x | x = (4 : ℝ)} = 1 ∧
    (∫ x, tmb x ∂P) = 1000000 ∧
    v = 0 ∧ cv = 0 ∧
    (|v / (1000000 / (4 / 10 ^ 6)) - 1| = 1 ∧
      |cv / (1 / Real.sqrt 4) - 1| = 1) := by
  have h := Domains.Biology.CancerGenomics.TumorMutationalBurdenBinomialSamplingError.binomial_sampling_error
    Bin(ℝ, 4, (1 : I)) id 4 1000000 (4 / 10 ^ 6) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) HasLaw.id
  dsimp only at h ⊢
  have hv : Var[fun x : ℝ => x / (4 / 10 ^ 6); Bin(ℝ, 4, (1 : I))] = 0 := by
    convert h.2.2.1 using 1 <;> norm_num
  refine ⟨?_, ?_, hv, ?_, ?_⟩
  · have hprob := h.1 4
    norm_num [MathlibExt.Biology.CancerGenomics.DetectionPower.binomPmf, Nat.choose] at hprob
    exact hprob
  · simpa using h.2.1
  · convert h.2.2.2.1 using 1 <;> norm_num
  · rw [hv]
    norm_num

example :
    let P := Bin(ℝ, 4, (1 : I))
    let tmb := fun x : ℝ => x / (4 / 10 ^ 6)
    let v := Var[tmb; P]
    let cv := Real.sqrt v / 1000000
    |v / (1000000 / (4 / 10 ^ 6)) - 1| ≤ 1 ∧
      |cv / (1 / Real.sqrt 4) - 1| ≤ 1 := by
  have h := Domains.Biology.CancerGenomics.TumorMutationalBurdenBinomialSamplingError.binomial_sampling_error
    Bin(ℝ, 4, (1 : I)) id 4 1000000 (4 / 10 ^ 6) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) HasLaw.id
  convert h.2.2.2.2.2 1 (by norm_num) (by norm_num) using 1 <;> norm_num

end DomainsTest.Biology.CancerGenomics.TumorMutationalBurdenBinomialSamplingError
