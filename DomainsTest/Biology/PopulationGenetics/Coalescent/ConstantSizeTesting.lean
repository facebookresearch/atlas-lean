/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.ConstantSizeTesting
import MathlibExt.Probability.Distributions.GammaMoments

/-!
# Tests for the holding times of Kingman trees at a constant population size

`sampleLaw n L N` is a probability measure. At size `1` it is the product of `L` copies of
Kingman's holding-time law `piMeasure n`. For `N > 0` the waiting time of a tree while `k`
lineages remain is exponential with rate `(k.choose 2) / N`, so two gene copies of a haploid
population of size `N` coalesce after `N` generations on average.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.ConstantSizeTesting

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.ConstantSizeTesting

/-- The law of the waiting times is a probability measure, for every size `N`. -/
example (n L : ℕ) (N : ℝ) : IsProbabilityMeasure (sampleLaw n L N) := inferInstance

/-- At size `1`, the law of the waiting times is the product of `L` copies of Kingman's
holding-time law. -/
example (n L : ℕ) : sampleLaw n L 1 = Measure.pi fun _ : Fin L => piMeasure n := by
  simp [sampleLaw]

/-- For `N > 0`, the waiting time of tree `i` while `k` lineages remain is exponential with rate
`(k.choose 2) / N`. -/
theorem map_waitingTime_sampleLaw (n L : ℕ) {N : ℝ} (hN : 0 < N) (i : Fin L)
    (k : (Finset.Icc 2 n : Finset ℕ)) :
    (sampleLaw n L N).map (fun w => w i k) =
      expMeasure ((((k : ℕ).choose 2 : ℕ) : ℝ) / N) := by
  have hscale : Measurable fun (t : (Finset.Icc 2 n : Finset ℕ) → ℝ) k => N * t k :=
    Measurable.of_eval fun k => measurable_const.mul (measurable_pi_apply k)
  have : IsProbabilityMeasure ((piMeasure n).map fun t k => N * t k) :=
    (Measure.isProbabilityMeasure_map_iff hscale.aemeasurable).2 inferInstance
  have hN' : Measurable fun x : ℝ => N * x := measurable_const.mul measurable_id
  have hw : (fun w : WaitingTimes n L => w i k) = (fun t => t k) ∘ Function.eval i := rfl
  have ht : ((fun t => t k) ∘ fun (t : (Finset.Icc 2 n : Finset ℕ) → ℝ) k => N * t k) =
      (fun x => N * x) ∘ Function.eval k := rfl
  rw [hw, ← Measure.map_map (measurable_pi_apply k) (measurable_pi_apply i), sampleLaw,
    (measurePreserving_eval _ i).map_eq, Measure.map_map (measurable_pi_apply k) hscale, ht,
    ← Measure.map_map hN' (measurable_pi_apply k), piMeasure,
    (measurePreserving_eval _ k).map_eq,
    expMeasure, gammaMeasure_map_const_mul one_pos (KingmanTimes.choose_two_pos k.2) hN, expMeasure]

/-- Two gene copies of a haploid population of size `N` coalesce after `N` generations on
average. -/
example {N : ℝ} (hN : 0 < N) :
    ∫ w, w 0 ⟨2, Finset.mem_Icc.2 ⟨le_rfl, le_rfl⟩⟩ ∂sampleLaw 2 1 N = N := by
  have h := integral_map (μ := sampleLaw 2 1 N) (f := fun x => x)
    (φ := fun w : WaitingTimes 2 1 => w 0 ⟨2, Finset.mem_Icc.2 ⟨le_rfl, le_rfl⟩⟩)
    (measurable_pi_apply (0 : Fin 1)).eval.aemeasurable (by fun_prop)
  rw [map_waitingTime_sampleLaw 2 1 hN, integral_id_expMeasure (div_pos (by norm_num) hN)] at h
  rw [← h]
  norm_num

end DomainsTest.Biology.PopulationGenetics.Coalescent.ConstantSizeTesting
