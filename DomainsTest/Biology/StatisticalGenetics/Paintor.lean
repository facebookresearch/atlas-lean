/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.Paintor

/-!
# Tests for PAINTOR fine-mapping

`DomainsTest.Biology.StatisticalGenetics.Paintor.annotations`, `DomainsTest.Biology.StatisticalGenetics.Paintor.effects`,
`DomainsTest.Biology.StatisticalGenetics.Paintor.observation`, and `DomainsTest.Biology.StatisticalGenetics.Paintor.coefficients` specify
two loci, each with two SNPs and one binary annotation, distinct conditional means, and
unequal inclusion priors. The tests specialize the model theorem to identity LD matrices and cap
one, retaining the Gaussian density hypotheses.

## Main results

* `DomainsTest.Biology.StatisticalGenetics.Paintor.priors`: both annotation values and full prior normalization.
* `DomainsTest.Biology.StatisticalGenetics.Paintor.capped_support`: retained null and singleton configurations and
  an excluded two-causal configuration.
* `DomainsTest.Biology.StatisticalGenetics.Paintor.posteriors`: positive evidence and likelihood, normalized capped
  posteriors, inclusion bounds, and zero mass outside the cap.
* `DomainsTest.Biology.StatisticalGenetics.Paintor.em_interpolation`: concavity between distinct coefficient vectors.
* `DomainsTest.Biology.StatisticalGenetics.Paintor.fitted_ratio`: the fitted likelihood ratio is at least one and
  its statistic has the stated nonnegative logarithmic form.

Source: G. Kichaev et al., "Integrating functional data to prioritize causal variants in
statistical fine-mapping studies", PLoS Genetics 10 (2014), e1004722,
https://doi.org/10.1371/journal.pgen.1004722, Methods, "PAINTOR probabilistic model" (Equations
1–5), "Model fitting", and "Measuring enrichment significance".
-/

namespace DomainsTest.Biology.StatisticalGenetics.Paintor

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.PaintorWanted
open scoped BigOperators

private def annotations (_ : Fin 2) (i : Fin 2) (_ : Fin 1) : Bool := decide (i = 0)

private noncomputable def effects (j i : Fin 2) : ℝ := 1 + (j : ℝ) + (i : ℝ)

private noncomputable def observation (j : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (if j = 0 then ![3, 0] else ![0, 3])

private noncomputable def coefficients : Option (Fin 1) → ℝ
  | none => Real.log 2
  | some _ => Real.log 3

private theorem priors
    (f : Fin 2 → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hDensity : ∀ j C, conditionalLaw (1 : Matrix (Fin 2) (Fin 2) ℝ) (effects j) C =
      volume.withDensity (fun z => ENNReal.ofReal (f j C z)))
    (hContinuous : ∀ j C, Continuous (f j C)) (hPositive : ∀ j C z, 0 < f j C z) :
    inclusionPrior (annotations 0) coefficients 0 = 6 / 7 ∧
      inclusionPrior (annotations 0) coefficients 1 = 2 / 3 ∧
      (∑ C : Fin 2 → Bool, configurationPrior (annotations 0) coefficients C) = 1 := by
  have h := (paintor_model_properties 2 1 (fun _ => 2) (fun _ => 1) effects annotations
    observation f 1 coefficients (fun _ => Matrix.PosSemidef.one) (fun _ _ => by simp)
    hDensity hContinuous hPositive).1 coefficients 0
  refine ⟨?_, ?_, h.2⟩
  · convert h.1 0 using 1
    norm_num [annotations, coefficients, Fin.sum_univ_one, Real.exp_neg, Real.exp_add,
      Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  · convert h.1 1 using 1
    norm_num [annotations, coefficients, Fin.sum_univ_one, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]

private theorem capped_support :
    (fun _ : Fin 2 => false) ∈ configurations 2 1 ∧
      (fun i : Fin 2 => decide (i = 0)) ∈ configurations 2 1 ∧
      (fun _ : Fin 2 => true) ∉ configurations 2 1 := by
  classical
  simp only [configurations, Finset.mem_filter, Finset.mem_univ, true_and]
  norm_num [Finset.univ_fin2, Finset.filter_insert]

private theorem posteriors
    (f : Fin 2 → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hDensity : ∀ j C, conditionalLaw (1 : Matrix (Fin 2) (Fin 2) ℝ) (effects j) C =
      volume.withDensity (fun z => ENNReal.ofReal (f j C z)))
    (hContinuous : ∀ j C, Continuous (f j C)) (hPositive : ∀ j C z, 0 < f j C z) :
    0 < likelihood annotations f observation 1 coefficients ∧
      ∀ j, 0 < evidence (annotations j) (f j) (observation j) 1 coefficients ∧
        (∑ C ∈ configurations 2 1,
          configurationPosterior (annotations j) (f j) (observation j) 1 coefficients C) = 1 ∧
        configurationPosterior (annotations j) (f j) (observation j) 1 coefficients
          (fun _ => true) = 0 ∧
        ∀ i, 0 ≤ inclusionPosterior (annotations j) (f j) (observation j) 1 coefficients i ∧
          inclusionPosterior (annotations j) (f j) (observation j) 1 coefficients i ≤ 1 := by
  classical
  have h := (paintor_model_properties 2 1 (fun _ => 2) (fun _ => 1) effects annotations
    observation f 1 coefficients (fun _ => Matrix.PosSemidef.one) (fun _ _ => by simp)
    hDensity hContinuous hPositive).2.1 coefficients
  refine ⟨h.1, fun j => ⟨(h.2 j).1, (h.2 j).2.1, ?_, (h.2 j).2.2⟩⟩
  simp [configurationPosterior, capped_support.2.2]

private theorem em_interpolation
    (f : Fin 2 → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hDensity : ∀ j C, conditionalLaw (1 : Matrix (Fin 2) (Fin 2) ℝ) (effects j) C =
      volume.withDensity (fun z => ENNReal.ofReal (f j C z)))
    (hContinuous : ∀ j C, Continuous (f j C)) (hPositive : ∀ j C z, 0 < f j C z) :
    (1 / 3 : ℝ) * emObjective annotations f observation 1 coefficients (fun _ => 0) +
      (2 / 3 : ℝ) * emObjective annotations f observation 1 coefficients (fun _ => 1) ≤
        emObjective annotations f observation 1 coefficients (fun _ => 2 / 3) := by
  have h := (paintor_model_properties 2 1 (fun _ => 2) (fun _ => 1) effects annotations
    observation f 1 coefficients (fun _ => Matrix.PosSemidef.one) (fun _ _ => by simp)
    hDensity hContinuous hPositive).2.2.1
  have h' := h.2 (Set.mem_univ (fun _ : Option (Fin 1) => (0 : ℝ)))
    (Set.mem_univ (fun _ : Option (Fin 1) => (1 : ℝ)))
    (show 0 ≤ (1 / 3 : ℝ) by norm_num) (show 0 ≤ (2 / 3 : ℝ) by norm_num) (by norm_num)
  simpa only [Pi.add_def, Pi.smul_def, smul_eq_mul, mul_zero, zero_add, mul_one] using h'

private theorem fitted_ratio
    (f : Fin 2 → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hDensity : ∀ j C, conditionalLaw (1 : Matrix (Fin 2) (Fin 2) ℝ) (effects j) C =
      volume.withDensity (fun z => ENNReal.ofReal (f j C z)))
    (hContinuous : ∀ j C, Continuous (f j C)) (hPositive : ∀ j C z, 0 < f j C z)
    (γfull γnull : Option (Fin 1) → ℝ)
    (hfull : MaximumLikelihoodFit annotations f observation 1 γfull)
    (hnull : WithoutAnnotationFit annotations f observation 1 0 γnull) :
    1 ≤ likelihood annotations f observation 1 γfull /
      likelihood annotations f observation 1 γnull ∧
      0 ≤ annotationLRT annotations f observation 1 γfull γnull ∧
      annotationLRT annotations f observation 1 γfull γnull =
        2 * Real.log (likelihood annotations f observation 1 γfull /
          likelihood annotations f observation 1 γnull) := by
  have h := paintor_model_properties 2 1 (fun _ => 2) (fun _ => 1) effects annotations
    observation f 1 coefficients (fun _ => Matrix.PosSemidef.one) (fun _ _ => by simp)
    hDensity hContinuous hPositive
  refine ⟨?_, h.2.2.2 0 γfull γnull hfull hnull⟩
  apply (le_div_iff₀ (h.2.1 γnull).1).2
  simpa using hfull (Set.mem_univ γnull)

end DomainsTest.Biology.StatisticalGenetics.Paintor
