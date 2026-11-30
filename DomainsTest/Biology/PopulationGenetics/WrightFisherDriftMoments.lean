/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.WrightFisherDriftMoments
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open MathlibExt.Biology.PopulationGenetics.WrightFisherChain
open MathlibExt.Probability.FiniteMarkovChain MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace DomainsTest.Biology.PopulationGenetics.WrightFisherDriftMoments

noncomputable section

private def oneGeneration : StochasticMatrix 2 :=
  ⟨(wrightFisher 2).matPow 1, (wrightFisher 2).matPow_nonneg 1, (wrightFisher 2).matPow_row_sum 1⟩

private def frequency (j : Fin 3) : ℝ := (bernstein.z j : ℝ)

-- One segregating locus with two gene copies starts with one reference copy.
private def law : Measure (Unit → Fin 3) :=
  Measure.pi fun _ ↦ finiteChainKernel oneGeneration 1

private instance : IsProbabilityMeasure law := by
  unfold law
  infer_instance

private lemma law_mass (j : Fin 3) :
    (finiteChainKernel oneGeneration 1).real {j} = if j = 1 then 1 / 2 else 1 / 4 := by
  have h := finiteChainKernel_apply oneGeneration 1 ({j} : Finset (Fin 3))
  simp only [Finset.coe_singleton, Finset.sum_singleton] at h
  rw [measureReal_def, h, ENNReal.toReal_ofReal (oneGeneration.nonneg _ _)]
  change (wrightFisher 2).matPow 1 1 j = _
  rw [StochasticMatrix.matPow_one, wrightFisher_prob, coe_z]
  fin_cases j <;> norm_num

private lemma exact_integral (f : Fin 3 → ℝ) :
    (∫ x, f (x ()) ∂law) = (1 / 4) * f 0 + (1 / 2) * f 1 + (1 / 4) * f 2 := by
  rw [law, integral_comp_eval (i := ()) (μ := fun _ : Unit ↦ finiteChainKernel oneGeneration 1)
    (measurable_of_finite f).aestronglyMeasurable, integral_fintype .of_finite]
  have hsum : (∑ j : Fin 3, (finiteChainKernel oneGeneration 1).real {j} • f j) =
      ∑ j : Fin 3, (if j = 1 then 1 / 2 else 1 / 4) * f j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact congrArg (· * f j) (law_mass j)
  rw [hsum]
  norm_num [Fin.sum_univ_succ, add_assoc]

-- Independently enumerate the masses 1/4, 1/2, 1/4 at frequencies 0, 1/2, 1.
example : (∫ x, frequency (x ()) ∂law) = 1 / 2 ∧
    variance (fun x ↦ frequency (x ())) law = 1 / 8 := by
  have hm : (∫ x, frequency (x ()) ∂law) = 1 / 2 := by
    rw [exact_integral]
    norm_num [frequency, coe_z]
  refine ⟨hm, ?_⟩
  rw [variance_eq_sub .of_discrete, hm]
  simp only [Pi.pow_apply]
  rw [exact_integral (fun j ↦ frequency j ^ 2)]
  norm_num [frequency, coe_z]

-- API client, with the same generation law and common drift coefficient 1/2.
example : (∫ x, frequency (x ()) ∂law) = 1 / 2 ∧
    variance (fun x ↦ frequency (x ())) law = 1 / 8 := by
  have h := independent_drift_moments (M := 2) (by norm_num) 1 (fun _ : Unit ↦ 1)
  refine ⟨?_, ?_⟩
  · simpa [law, oneGeneration, frequency, coe_z] using h.2.2.2.2.1 ()
  · have hv := h.2.2.2.2.2 ()
    norm_num [law, oneGeneration, frequency, coe_z] at hv ⊢
    exact hv

end

end DomainsTest.Biology.PopulationGenetics.WrightFisherDriftMoments
