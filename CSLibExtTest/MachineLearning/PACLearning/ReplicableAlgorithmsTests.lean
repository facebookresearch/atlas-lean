/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.ReplicableAlgorithms
import CSLibExt.Probability.PMF

/-!
# Replicable learning tests

A fair bit used as a shared seed gives disagreement zero; a fair bit read from a fresh sample,
or drawn privately, gives disagreement one half. The one-run law, distribution-family bounds,
and closed estimation interval are checked separately.
-/

namespace Cslib.MachineLearning.PACLearning

open MeasureTheory ProbabilityTheory SeededSampleAlgorithm
open scoped ENNReal

private noncomputable def point {Z : Type*} [MeasurableSpace Z] (z : Z) : ProbabilityMeasure Z :=
  (Measure.dirac z).toProbabilityMeasure

private noncomputable def fair : ProbabilityMeasure Bool :=
  (Cslib.Probability.PMF.uniformOfFintype Bool).toMeasure.toProbabilityMeasure

private theorem fair_singleton (b : Bool) : (fair : Measure Bool) {b} = 2⁻¹ := by
  change (Cslib.Probability.PMF.uniformOfFintype Bool).toMeasure {b} = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  simp

private def mismatch : Set (Bool × Bool) := {y | y.1 ≠ y.2}

private theorem measurableSet_mismatch : MeasurableSet mismatch :=
  MeasurableSet.of_discrete

private theorem fair_prod_mismatch : (fair : Measure Bool).prod fair mismatch = 2⁻¹ := by
  have h : mismatch = ({(false, true)} : Set (Bool × Bool)) ∪ {(true, false)} := by
    ext ⟨b, c⟩
    cases b <;> cases c <;> simp [mismatch]
  rw [h, measure_union (by simp) (measurableSet_singleton _)]
  rw [← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton (a := true) (b := false)]
  simp only [Measure.prod_prod, fair_singleton]
  rw [← add_mul, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]

private noncomputable def seedBit : SeededSampleAlgorithm Bool Bool Bool 0 :=
  ⟨fair, Kernel.deterministic Prod.fst measurable_fst⟩

private theorem seedBit_mismatch (D : ProbabilityMeasure Bool) :
    (seedBit.sharedSeedOutputLaw D : Measure (Bool × Bool)) mismatch = 0 := by
  rw [sharedSeedOutputLaw_apply _ _ measurableSet_mismatch]
  simp only [seedBit, mk_seedLaw_outputKernel, Kernel.deterministic_comp_eq_map,
    ← Kernel.fst_eq, Kernel.fst_prod, Kernel.id_apply, Measure.dirac_prod_dirac]
  simp [mismatch]

private noncomputable def sampleBit : SeededSampleAlgorithm Bool Bool Bool 1 :=
  ⟨point false, Kernel.deterministic (fun p => p.2 0) ((measurable_pi_apply 0).comp measurable_snd)⟩

private theorem sampleBit_mismatch (D : ProbabilityMeasure Bool) :
    (sampleBit.sharedSeedOutputLaw D : Measure (Bool × Bool)) mismatch =
      (D : Measure Bool).prod D mismatch := by
  rw [sharedSeedOutputLaw_apply _ _ measurableSet_mismatch]
  have hproj : Measurable (Function.eval (0 : Fin 1) : (Fin 1 → Bool) → Bool) :=
    measurable_pi_apply 0
  simp only [sampleBit, mk_seedLaw_outputKernel, Kernel.deterministic_comp_eq_map]
  simp_rw [show (fun p : Bool × (Fin 1 → Bool) => p.2 0) = Function.eval (0 : Fin 1) ∘ Prod.snd
      from rfl,
    Kernel.map_comp_right _ measurable_snd hproj, ← Kernel.snd_eq, Kernel.snd_prod,
    Kernel.map_const _ hproj, (measurePreserving_eval (fun _ : Fin 1 => (D : Measure Bool)) 0).map_eq,
    Kernel.const_apply]
  simp only [lintegral_const, measure_univ, mul_one]

example (D : ProbabilityMeasure Bool) : (sampleBit.outputLaw D : Measure Bool) = D := by
  rw [coe_outputLaw]
  simp only [sampleBit, mk_seedLaw_outputKernel, Measure.deterministic_comp_eq_map]
  have hproj : Measurable (Function.eval (0 : Fin 1) : (Fin 1 → Bool) → Bool) :=
    measurable_pi_apply 0
  rw [show (fun p : Bool × (Fin 1 → Bool) => p.2 0) = Function.eval (0 : Fin 1) ∘ Prod.snd
      from rfl,
    ← Measure.map_map hproj measurable_snd, ← Measure.snd, Measure.snd_prod,
    (measurePreserving_eval (fun _ : Fin 1 => (D : Measure Bool)) 0).map_eq]

private noncomputable def privateBit : SeededSampleAlgorithm Bool Bool Bool 0 :=
  ⟨point false, Kernel.const _ (fair : Measure Bool)⟩

-- This has the same one-run law as the shared bit, but its private draws are independent.
example (D : ProbabilityMeasure Bool) :
    (privateBit.sharedSeedOutputLaw D : Measure (Bool × Bool)) mismatch = 2⁻¹ := by
  rw [sharedSeedOutputLaw_apply _ _ measurableSet_mismatch]
  simp only [privateBit, mk_seedLaw_outputKernel, Kernel.const_comp', Kernel.const_apply,
    fair_prod_mismatch, lintegral_const, measure_univ, mul_one]

example (D : ProbabilityMeasure Bool) : (seedBit.outputLaw D : Measure Bool) = fair := by
  rw [coe_outputLaw]
  simp [seedBit, mk_seedLaw_outputKernel, Measure.deterministic_comp_eq_map]

-- Strong replicability, including the empty-sample case, and its use by a client.
private theorem seedBit_strong : seedBit.IsReplicable Set.univ 0 := by
  rw [isReplicable_iff]
  intro D _
  exact (seedBit_mismatch D).le

example (D : ProbabilityMeasure Bool) :
    (seedBit.sharedSeedOutputLaw D : Measure (Bool × Bool)) mismatch ≤ 0 :=
  (seedBit.isReplicable_iff _ _).mp seedBit_strong D (Set.mem_univ D)

-- The sample-reading algorithm is replicable on a point-mass family, but not on all laws.
example : sampleBit.IsReplicable {point false} 0 := by
  rw [isReplicable_iff]
  intro D hD
  have hD' : D = point false := Set.mem_singleton_iff.mp hD
  subst D
  change (sampleBit.sharedSeedOutputLaw (point false) : Measure (Bool × Bool)) mismatch ≤ 0
  rw [sampleBit_mismatch]
  change (Measure.dirac false).prod (Measure.dirac false) mismatch ≤ 0
  simp [Measure.dirac_prod_dirac, mismatch]

example : ¬ sampleBit.IsReplicable Set.univ 0 := by
  intro h
  have hf := (sampleBit.isReplicable_iff _ _).mp h fair (Set.mem_univ fair)
  change (sampleBit.sharedSeedOutputLaw fair : Measure (Bool × Bool)) mismatch ≤ 0 at hf
  rw [sampleBit_mismatch, fair_prod_mismatch] at hf
  exact (not_le_of_gt (by norm_num : (0 : ℝ≥0∞) < 2⁻¹)) hf

example : sampleBit.IsReplicable {fair} 2⁻¹ := by
  rw [isReplicable_iff]
  intro D hD
  have hD' : D = fair := Set.mem_singleton_iff.mp hD
  subst D
  exact ((sampleBit_mismatch fair).trans fair_prod_mismatch).le

private theorem privateBit_error (D : ProbabilityMeasure Bool) :
    (privateBit.outputLaw D : Measure Bool) ({true} : Set Bool)ᶜ = 2⁻¹ := by
  have hset : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
  rw [hset, coe_outputLaw]
  simpa [privateBit, mk_seedLaw_outputKernel] using fair_singleton false

example : privateBit.IsAccurate Set.univ (fun _ => {true}) 2⁻¹ := by
  rw [isAccurate_iff]
  intro D _
  exact ⟨measurableSet_singleton _, (privateBit_error D).le⟩

example : ¬ privateBit.IsAccurate {fair} (fun _ => {true}) 0 := by
  intro h
  have hf := ((privateBit.isAccurate_iff _ _ _).mp h fair (by simp)).2
  rw [privateBit_error] at hf
  exact (not_le_of_gt (by norm_num : (0 : ℝ≥0∞) < 2⁻¹)) hf

example : sampleBit.IsReplicable ∅ 0 := by
  simp [isReplicable_iff]

example : privateBit.IsAccurate ∅ (fun _ => ∅) 0 := by
  simp [isAccurate_iff]

private noncomputable def fixed (x : ℝ) : SeededSampleAlgorithm Bool Bool ℝ 0 :=
  ⟨point false, Kernel.const _ (Measure.dirac x)⟩

-- Both endpoints of the acceptance interval count as correct.
example (x : ℝ) (hx : x = -1 ∨ x = 1) : (fixed x).IsEstimator {fair} (fun _ => 0) 1 0 := by
  rw [isEstimator_iff]
  intro D _
  rw [coe_outputLaw]
  have h : x ∈ Set.Icc ((0 : ℝ) - 1) (0 + 1) := by
    rcases hx with rfl | rfl <;> norm_num
  simp only [fixed, mk_seedLaw_outputKernel, Measure.const_comp, measure_univ, one_smul,
    Measure.dirac_apply' _ measurableSet_Icc.compl]
  rw [Set.indicator_of_notMem (by simpa only [Set.mem_compl_iff, not_not] using h)]

example : ¬ (fixed 1).IsEstimator {fair} (fun _ => 0) 0 0 := by
  intro h
  have he := ((fixed 1).isEstimator_iff _ _ _ _).mp h fair (by simp)
  rw [coe_outputLaw] at he
  norm_num [fixed, mk_seedLaw_outputKernel, Measure.dirac_apply' _ measurableSet_Icc.compl] at he

-- A negative tolerance gives an empty acceptable interval even for the exact target.
example : ¬ (fixed 0).IsEstimator {fair} (fun _ => 0) (-1) 0 := by
  intro h
  have he := ((fixed 0).isEstimator_iff _ _ _ _).mp h fair (by simp)
  rw [coe_outputLaw] at he
  norm_num [fixed, mk_seedLaw_outputKernel, Measure.dirac_apply' _ measurableSet_Icc.compl] at he

end Cslib.MachineLearning.PACLearning
