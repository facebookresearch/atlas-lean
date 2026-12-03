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
open Domains.Biology.PopulationGenetics.WrightFisherDriftMoments
open MathlibExt.Probability.FiniteMarkovChain MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace DomainsTest.Biology.PopulationGenetics.WrightFisherDriftMoments

noncomputable section

private def oneGeneration : StochasticMatrix 2 := (wrightFisher 2).pow 1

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
  have hp : oneGeneration.prob 1 j = (wrightFisher 2).prob 1 j := by
    rw [oneGeneration, ← StochasticMatrix.matPow_one ((wrightFisher 2).pow 1),
      StochasticMatrix.matPow_pow, Nat.mul_one, StochasticMatrix.matPow_one]
  rw [measureReal_def, h, ENNReal.toReal_ofReal (oneGeneration.nonneg _ _),
    hp, wrightFisher_prob, coe_z]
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

-- From one copy at each locus, the two loss events each have probability 1/4.
-- Their intersection has probability 1/16, not the 1/4 from reusing a single draw.
example :
    let ν := Measure.pi (fun _ : Fin 2 ↦ finiteChainKernel oneGeneration 1)
    ν.real {x | x 0 = 0 ∧ x 1 = 0} = 1 / 16 ∧
      iIndepFun (fun i x ↦ frequency (x i)) ν := by
  intro ν
  constructor
  · have he : {x : Fin 2 → Fin 3 | x 0 = 0 ∧ x 1 = 0} = {fun _ ↦ 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff, Fin.forall_fin_two]
    change (Measure.pi (fun _ : Fin 2 ↦ finiteChainKernel oneGeneration 1)).real _ = _
    rw [he, measureReal_def, Measure.pi_singleton, Fin.prod_univ_two, ENNReal.toReal_mul]
    change (finiteChainKernel oneGeneration 1).real {0} *
      (finiteChainKernel oneGeneration 1).real {0} = _
    rw [law_mass 0]
    norm_num
  · -- Check that this is also the two-locus law in the public theorem.
    have h := independent_drift_moments (M := 2) (by norm_num) 1 (fun _ : Fin 2 ↦ 1)
    exact h.2.2.2.1

end

end DomainsTest.Biology.PopulationGenetics.WrightFisherDriftMoments
