/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.GaussianCueCombination
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Gaussian cue combination

## Main results

`DomainsTest.Biology.Neuroscience.GaussianCueCombination.one_cue` checks likelihood uniqueness,
unbiasedness, the Gaussian law and variance for one cue of standard deviation two.
`DomainsTest.Biology.Neuroscience.GaussianCueCombination.two_cues` checks the weighted Gaussian
law, the product-over-sum variance and strict improvement for standard deviations one and two.
`DomainsTest.Biology.Neuroscience.GaussianCueCombination.two_cue_likelihood` checks maximality
at the weighted estimate and strict loss for every other candidate on two unequal cues.
`DomainsTest.Biology.Neuroscience.GaussianCueCombination.three_cues` checks strict improvement
for three independent cues with standard deviations one, two and three.
`DomainsTest.Biology.Neuroscience.GaussianCueCombination.equal_coefficients` checks unbiasedness
and the optimality bound for equal coefficients on the two unequal cues.

`DomainsTest.Biology.Neuroscience.GaussianCueCombination.coordinate_law` supplies the marginal
Gaussian laws for the coordinate projections. All cases use product Gaussian probability spaces.

## References

M. O. Ernst and M. S. Banks, "Humans integrate visual and haptic information in a
statistically optimal fashion", Nature 415 (2002), 429–433,
https://doi.org/10.1038/415429a, Equations 1–3, pp. 429–430, and the lowest-variance
property on p. 430.
-/

namespace DomainsTest.Biology.Neuroscience.GaussianCueCombination

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.MetaAnalysis
open Domains.Biology.Neuroscience.GaussianCueCombination

private theorem coordinate_law {n : ℕ} (σ : Fin n → ℝ) (i : Fin n) :
    HasLaw (fun ω : Fin n → ℝ => ω i) (gaussianReal 0 (Real.toNNReal (σ i ^ 2)))
      (Measure.pi fun j => gaussianReal 0 (Real.toNNReal (σ j ^ 2))) :=
  (measurePreserving_eval (fun j => gaussianReal 0 (Real.toNNReal (σ j ^ 2))) i).hasLaw

private theorem one_cue :
    let P := Measure.pi fun _ : Fin 1 => gaussianReal 0 4
    (∀ (ω : Fin 1 → ℝ) s,
      gaussianPDFReal s 4 (5 + ω 0) ≤ gaussianPDFReal (5 + ω 0) 4 (5 + ω 0) ∧
      (gaussianPDFReal s 4 (5 + ω 0) = gaussianPDFReal (5 + ω 0) 4 (5 + ω 0) ↔
        s = 5 + ω 0)) ∧
    (∫ ω, 5 + ω 0 ∂P) = 5 ∧
    HasLaw (fun ω => 5 + ω 0) (gaussianReal 5 4) P ∧
    Var[fun ω => 5 + ω 0; P] = 4 := by
  have h := maximum_likelihood_gaussian_cue_combination
    (Measure.pi fun _ : Fin 1 => gaussianReal 0 4) 1 (by norm_num) 5
    (fun _ => 2) (fun _ => by norm_num) (fun i ω => ω i)
    (fun i => by
      have hc := coordinate_law (fun _ : Fin 1 => (2 : ℝ)) i
      norm_num at hc ⊢
      exact hc)
    (iIndepFun_pi (fun _ => measurable_id.aemeasurable))
  have hmaximum := h.1
  have hmean := h.2.1
  have hlaw := h.2.2.1
  have hvar := h.2.2.2.1
  norm_num [inverseVarianceWeights] at hmaximum hmean hlaw hvar
  exact ⟨hmaximum, hmean, hlaw, hvar⟩

/-- `DomainsTest.Biology.Neuroscience.GaussianCueCombination.two_cues` verifies a Gaussian
estimate with weights `4/5` and `1/5`, variance `4/5`, the two-cue formula, and strict
variance improvement when the cue standard deviations are one and two. -/
public theorem two_cues :
    let P := Measure.pi fun i : Fin 2 => gaussianReal 0 (Real.toNNReal (![1, 2] i ^ 2))
    HasLaw (fun ω => (4 / 5 : ℝ) * (5 + ω 0) + (1 / 5 : ℝ) * (5 + ω 1))
      (gaussianReal 5 (Real.toNNReal (4 / 5))) P ∧
    Var[fun ω => (4 / 5 : ℝ) * (5 + ω 0) + (1 / 5 : ℝ) * (5 + ω 1); P] = 4 / 5 ∧
    (4 / 5 : ℝ) = (1 ^ 2 * 2 ^ 2) / (1 ^ 2 + 2 ^ 2) ∧
    (4 / 5 : ℝ) < 1 ^ 2 ∧ (4 / 5 : ℝ) < 2 ^ 2 := by
  let σ : Fin 2 → ℝ := ![1, 2]
  let P := Measure.pi fun i => gaussianReal 0 (Real.toNNReal (σ i ^ 2))
  have h := maximum_likelihood_gaussian_cue_combination P 2 (by norm_num) 5 σ
    (by intro i; fin_cases i <;> norm_num [σ]) (fun i ω => ω i)
    (coordinate_law σ) (iIndepFun_pi (fun _ => measurable_id.aemeasurable))
  have hgaussian := h.2.2.1
  have hvar := h.2.2.2.1
  have htwo := h.2.2.2.2.2.1 rfl 0 1 (by decide)
  have hstrict := h.2.2.2.2.1 (by norm_num)
  norm_num [inverseVarianceWeights, Fin.sum_univ_two, σ] at hgaussian hvar
  refine ⟨hgaussian, hvar, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · convert htwo using 1 <;> norm_num [σ, Fin.sum_univ_two]
  · convert hstrict 0 using 1 <;> norm_num [σ, Fin.sum_univ_two]
  · convert hstrict 1 using 1 <;> norm_num [σ, Fin.sum_univ_two]

private theorem two_cue_likelihood :
    let x : Fin 2 → ℝ := ![5, 10]
    let m := (4 / 5 : ℝ) * x 0 + (1 / 5 : ℝ) * x 1
    ∀ s : ℝ,
      gaussianPDFReal s 1 (x 0) * gaussianPDFReal s 4 (x 1) ≤
        gaussianPDFReal m 1 (x 0) * gaussianPDFReal m 4 (x 1) ∧
      (s ≠ m → gaussianPDFReal s 1 (x 0) * gaussianPDFReal s 4 (x 1) <
        gaussianPDFReal m 1 (x 0) * gaussianPDFReal m 4 (x 1)) := by
  let σ : Fin 2 → ℝ := ![1, 2]
  let P := Measure.pi fun i => gaussianReal 0 (Real.toNNReal (σ i ^ 2))
  have h := maximum_likelihood_gaussian_cue_combination P 2 (by norm_num) 0 σ
    (by intro i; fin_cases i <;> norm_num [σ]) (fun i ω => ω i)
    (coordinate_law σ) (iIndepFun_pi (fun _ => measurable_id.aemeasurable))
  have hmaximum := h.1 (![5, 10])
  norm_num [inverseVarianceWeights, Fin.sum_univ_two, Fin.prod_univ_two, σ] at hmaximum ⊢
  intro s
  refine ⟨(hmaximum s).1, fun hs => ?_⟩
  exact lt_of_le_of_ne (hmaximum s).1 (fun he => hs ((hmaximum s).2.mp he))

private theorem three_cues :
    let P := Measure.pi fun i : Fin 3 => gaussianReal 0 (Real.toNNReal (![1, 2, 3] i ^ 2))
    Var[fun ω => ∑ i, inverseVarianceWeights (fun j => ![1, 2, 3] j ^ 2) i *
      (5 + ω i); P] = 36 / 49 ∧
    ∀ i : Fin 3, (36 / 49 : ℝ) < ![1, 2, 3] i ^ 2 := by
  let σ : Fin 3 → ℝ := ![1, 2, 3]
  let P := Measure.pi fun i => gaussianReal 0 (Real.toNNReal (σ i ^ 2))
  have h := maximum_likelihood_gaussian_cue_combination P 3 (by norm_num) 5 σ
    (by intro i; fin_cases i <;> norm_num [σ]) (fun i ω => ω i)
    (coordinate_law σ) (iIndepFun_pi (fun _ => measurable_id.aemeasurable))
  have hvar := h.2.2.2.1
  have hstrict := h.2.2.2.2.1 (by norm_num)
  norm_num [Fin.sum_univ_three, σ] at hvar hstrict
  refine ⟨?_, hstrict⟩
  simpa only [Fin.sum_univ_three] using hvar

private theorem equal_coefficients :
    let P := Measure.pi fun i : Fin 2 => gaussianReal 0 (Real.toNNReal (![1, 2] i ^ 2))
    (∫ ω, (1 / 2 : ℝ) * (5 + ω 0) + (1 / 2 : ℝ) * (5 + ω 1) ∂P) = 5 ∧
    (4 / 5 : ℝ) ≤
      Var[fun ω => (1 / 2 : ℝ) * (5 + ω 0) + (1 / 2 : ℝ) * (5 + ω 1); P] := by
  let σ : Fin 2 → ℝ := ![1, 2]
  let P := Measure.pi fun i => gaussianReal 0 (Real.toNNReal (σ i ^ 2))
  have h := maximum_likelihood_gaussian_cue_combination P 2 (by norm_num) 5 σ
    (by intro i; fin_cases i <;> norm_num [σ]) (fun i ω => ω i)
    (coordinate_law σ) (iIndepFun_pi (fun _ => measurable_id.aemeasurable))
  have hequal := h.2.2.2.2.2.2 (fun _ => 1 / 2) (by norm_num [Fin.sum_univ_two])
  rw [h.2.2.2.1] at hequal
  norm_num [Fin.sum_univ_two, σ] at hequal
  exact hequal

end DomainsTest.Biology.Neuroscience.GaussianCueCombination
