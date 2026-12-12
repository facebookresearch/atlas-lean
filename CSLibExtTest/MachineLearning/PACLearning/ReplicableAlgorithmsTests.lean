/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.ReplicableAlgorithms
import CSLibExt.MachineLearning.PACLearning.ReplicableComposition
import CSLibExt.Probability.PMF

/-!
# Replicable learning tests

A fair bit used as a shared seed gives disagreement zero; a fair bit read from a fresh sample,
or drawn privately, gives disagreement one half. A seed that gates a sample bit distinguishes
sharing just the seed from sharing neither draw or sharing both. The one-run law,
distribution-family bounds, and closed estimation interval are checked separately.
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

private theorem bool_prod_mismatch (μ : Measure Bool) [SFinite μ] :
    μ.prod μ mismatch = 2 * (μ {false} * μ {true}) := by
  have h : mismatch = ({(false, true)} : Set (Bool × Bool)) ∪ {(true, false)} := by
    ext ⟨b, c⟩
    cases b <;> cases c <;> simp [mismatch]
  rw [h, measure_union (by simp) (measurableSet_singleton _)]
  rw [← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton (a := true) (b := false)]
  simp only [Measure.prod_prod]
  rw [mul_comm (μ {true}), two_mul]

private theorem fair_prod_mismatch : (fair : Measure Bool).prod fair mismatch = 2⁻¹ := by
  rw [bool_prod_mismatch, fair_singleton, fair_singleton, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]

private theorem deterministic_sectR {S T U : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSpace U] (f : S × T → U) (hf : Measurable f) (s : S) :
    (Kernel.deterministic f hf).sectR s =
      Kernel.deterministic (fun t => f (s, t)) (hf.comp measurable_prodMk_left) := by
  ext t : 1
  simp only [Kernel.sectR_apply, Kernel.deterministic_apply]

private noncomputable def seedBit : SeededSampleAlgorithm Bool Bool Bool 0 :=
  ⟨fair, Kernel.deterministic Prod.fst measurable_fst⟩

private theorem seedBit_givenSeed (D : ProbabilityMeasure Bool) :
    seedBit.outputLawGivenSeed D = Kernel.id := by
  ext ω : 1
  rw [outputLawGivenSeed_apply, seedBit, (mk_seedLaw_outputKernel _ _).2]
  simp [deterministic_sectR, Measure.deterministic_comp_eq_map, Kernel.id_apply]

private theorem seedBit_mismatch (D : ProbabilityMeasure Bool) :
    (seedBit.sharedSeedOutputLaw D : Measure (Bool × Bool)) mismatch = 0 := by
  rw [sharedSeedOutputLaw_apply _ _ measurableSet_mismatch, seedBit_givenSeed]
  simp [mismatch, Kernel.id_apply, Measure.dirac_prod_dirac]

private noncomputable def sampleBit : SeededSampleAlgorithm Bool Bool Bool 1 :=
  ⟨point false, Kernel.deterministic (fun p => p.2 0) ((measurable_pi_apply 0).comp measurable_snd)⟩

private theorem sampleBit_mismatch (D : ProbabilityMeasure Bool) :
    (sampleBit.sharedSeedOutputLaw D : Measure (Bool × Bool)) mismatch =
      (D : Measure Bool).prod D mismatch := by
  rw [sharedSeedOutputLaw_apply _ _ measurableSet_mismatch]
  simp only [outputLawGivenSeed_apply, sampleBit, mk_seedLaw_outputKernel, deterministic_sectR,
    Measure.deterministic_comp_eq_map]
  simp_rw [(measurePreserving_eval (fun _ : Fin 1 => (D : Measure Bool)) 0).map_eq]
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

/- The conditional output is constant false for seed false, and the sole sample bit for seed true. -/
private def gatedOutput (p : Bool × (Fin 1 → Bool)) : Bool := p.1 && p.2 0

private noncomputable def gatedBit : SeededSampleAlgorithm Bool Bool Bool 1 :=
  ⟨fair, Kernel.deterministic gatedOutput Measurable.of_discrete⟩

private theorem gated_conditional (ω : Bool) :
    gatedBit.outputLawGivenSeed fair ω =
      if ω then (fair : Measure Bool) else Measure.dirac false := by
  rw [outputLawGivenSeed_apply, gatedBit, (mk_seedLaw_outputKernel _ _).2]
  rw [deterministic_sectR, Measure.deterministic_comp_eq_map]
  cases ω
  · simp [gatedOutput]
  · exact (measurePreserving_eval (fun _ : Fin 1 => (fair : Measure Bool)) 0).map_eq

private theorem half_mul_half : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ = 4⁻¹ := by
  rw [← ENNReal.mul_inv (by simp) (by simp)]
  congr 1
  norm_num

-- Half the shared seeds give zero disagreement, and half give two independent fair draws.
example : (gatedBit.sharedSeedOutputLaw fair : Measure (Bool × Bool)) mismatch = 4⁻¹ := by
  rw [sharedSeedOutputLaw_apply _ _ measurableSet_mismatch]
  simp_rw [gated_conditional]
  simp only [gatedBit, mk_seedLaw_outputKernel, lintegral_fintype, Fintype.sum_bool,
    Bool.false_eq_true, eq_self, ite_false, ite_true, Measure.dirac_prod_dirac,
    fair_prod_mismatch, fair_singleton]
  have h : Measure.dirac (false, false) mismatch = 0 := by simp [mismatch]
  rw [h, zero_mul, add_zero]
  exact half_mul_half

-- Independently sampled seeds give two independent one-run outputs of bias 1/4.
example :
    (gatedBit.outputLaw fair : Measure Bool).prod (gatedBit.outputLaw fair : Measure Bool)
      mismatch = 3 / 8 := by
  have htrue : (gatedBit.outputLaw fair : Measure Bool) {true} = 4⁻¹ := by
    rw [coe_outputLaw]
    simp only [gatedBit, mk_seedLaw_outputKernel, Measure.deterministic_comp_eq_map]
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton true)]
    have hpre : gatedOutput ⁻¹' {true} =
        ({true} : Set Bool) ×ˢ
          ((Function.eval (0 : Fin 1) : (Fin 1 → Bool) → Bool) ⁻¹' ({true} : Set Bool)) := by
      ext ⟨b, s⟩
      cases b <;> simp [gatedOutput, Function.eval]
    rw [hpre, Measure.prod_prod, fair_singleton, ← Measure.map_apply (measurable_pi_apply 0)
      (measurableSet_singleton true),
      (measurePreserving_eval (fun _ : Fin 1 => (fair : Measure Bool)) 0).map_eq, fair_singleton]
    exact half_mul_half
  have hc : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
  rw [bool_prod_mismatch, ← hc, prob_compl_eq_one_sub (measurableSet_singleton true), htrue]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.2 (by norm_num)) (by simp)]
  norm_num

-- Reusing both the seed and sample forces the two outputs to coincide.
example :
    (((fair : Measure Bool).prod (Measure.pi fun _ : Fin 1 => (fair : Measure Bool))).map
      (fun p => (gatedOutput p, gatedOutput p))) mismatch = 0 := by
  rw [Measure.map_apply Measurable.of_discrete measurableSet_mismatch]
  simp [mismatch]

private noncomputable def privateBit : SeededSampleAlgorithm Bool Bool Bool 0 :=
  ⟨point false, Kernel.const _ (fair : Measure Bool)⟩

-- This has the same one-run law as the shared bit, but its private draws are independent.
example (D : ProbabilityMeasure Bool) :
    (privateBit.sharedSeedOutputLaw D : Measure (Bool × Bool)) mismatch = 2⁻¹ := by
  rw [sharedSeedOutputLaw_apply _ _ measurableSet_mismatch]
  have h (ω : Bool) : (Kernel.const (Bool × (Fin 0 → Bool)) (fair : Measure Bool)).sectR ω =
      Kernel.const _ (fair : Measure Bool) := by
    ext S : 1
    simp only [Kernel.sectR_apply, Kernel.const_apply]
  simp only [outputLawGivenSeed_apply, privateBit, mk_seedLaw_outputKernel,
    h, Measure.const_comp, measure_univ, one_smul, fair_prod_mismatch, lintegral_const, mul_one]

example (D : ProbabilityMeasure Bool) : (seedBit.outputLaw D : Measure Bool) = fair := by
  rw [coe_outputLaw_eq_comp_outputLawGivenSeed, seedBit_givenSeed, Measure.id_comp]
  simp only [seedBit, mk_seedLaw_outputKernel]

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

-- The second query is chosen by the first output, not merely appended independently:
-- after true it reports a bit from its own fresh sample, after false it reports false.
private noncomputable def nextBit : Kernel (Bool × (Bool × (Fin 1 → Bool))) Bool :=
  Kernel.deterministic (fun x ↦ x.1 && x.2.2 0) Measurable.of_discrete

private instance : IsMarkovKernel nextBit := by unfold nextBit; infer_instance

private theorem next_given (a ω : Bool) :
    (secondStage nextBit (point false) a).outputLawGivenSeed fair ω =
      if a then (fair : Measure Bool) else Measure.dirac false := by
  rw [outputLawGivenSeed_apply]
  have k : (secondStage nextBit (point false) a).outputKernel =
      Kernel.deterministic (fun p : Bool × (Fin 1 → Bool) ↦ a && p.2 0) Measurable.of_discrete := by
    ext p : 1
    change (nextBit.comap (fun q ↦ (a, q)) measurable_prodMk_left) p = _
    rw [Kernel.comap_apply, nextBit, Kernel.deterministic_apply, Kernel.deterministic_apply]
  rw [k, deterministic_sectR, Measure.deterministic_comp_eq_map]
  cases a
  · simp
  · exact (measurePreserving_eval (fun _ : Fin 1 ↦ (fair : Measure Bool)) 0).map_eq

private theorem next_disagreement (a : Bool) :
    ((secondStage nextBit (point false) a).sharedSeedOutputLaw fair : Measure (Bool × Bool))
      {q | q.1 ≠ q.2} = if a then 2⁻¹ else 0 := by
  change ((secondStage nextBit (point false) a).sharedSeedOutputLaw fair : Measure (Bool × Bool))
    mismatch = _
  rw [sharedSeedOutputLaw_apply _ _ measurableSet_mismatch]
  simp_rw [next_given]
  cases a
  · simp only [Bool.false_eq_true, ite_false, Measure.dirac_prod_dirac, lintegral_const,
      measure_univ, mul_one]
    simp [mismatch]
  · simp only [ite_true, fair_prod_mismatch, lintegral_const, measure_univ, mul_one]

private theorem seed_atom (a b : Bool) :
    (seedBit.sharedSeedOutputLaw fair : Measure (Bool × Bool)) {(a, b)} =
      if a = b then 2⁻¹ else 0 := by
  rw [sharedSeedOutputLaw_apply _ _ (measurableSet_singleton _), seedBit_givenSeed]
  simp only [Kernel.id_apply, Measure.dirac_prod_dirac, seedBit, mk_seedLaw_outputKernel,
    lintegral_fintype, Fintype.sum_bool, fair_singleton]
  cases a <;> cases b <;> simp

private theorem sample_atom (a b : Bool) :
    (sampleBit.sharedSeedOutputLaw fair : Measure (Bool × Bool)) {(a, b)} = 4⁻¹ := by
  rw [sharedSeedOutputLaw_apply _ _ (measurableSet_singleton _)]
  simp only [outputLawGivenSeed_apply, sampleBit, mk_seedLaw_outputKernel, deterministic_sectR,
    Measure.deterministic_comp_eq_map]
  simp_rw [(measurePreserving_eval (fun _ : Fin 1 ↦ (fair : Measure Bool)) 0).map_eq]
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, fair_singleton, fair_singleton,
    half_mul_half, lintegral_const, measure_univ, mul_one]

-- A shared first bit always agrees. In the true branch the two fresh second samples
-- disagree half the time: the transcript disagreement probability is 1/4.
example : ((adaptiveCompPair seedBit nextBit (point false)).sharedSeedOutputLaw fair :
    Measure ((Bool × Bool) × (Bool × Bool))) {p | p.1 ≠ p.2} = 4⁻¹ := by
  rw [adaptiveCompPair_disagreement, lintegral_fintype, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, seed_atom, next_disagreement]
  simpa using half_mul_half

-- With an independent sample rather than a shared seed for the first bit, mismatched
-- prefixes already contribute 1/2; matched true prefixes contribute another 1/8.
example : ((adaptiveCompPair sampleBit nextBit (point false)).sharedSeedOutputLaw fair :
    Measure ((Bool × Bool) × (Bool × Bool))) {p | p.1 ≠ p.2} = 5 / 8 := by
  rw [adaptiveCompPair_disagreement, lintegral_fintype, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, sample_atom, next_disagreement]
  simp
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul]
  norm_num [ENNReal.toReal_div]

-- Uniform parameters give kρ exactly, including the empty transcript and the zero budget.
example (k : ℕ) (ρ : ℝ≥0∞) : boundSum (fun _ ↦ ρ) k = k * ρ := by
  simp [boundSum_eq_sum, nsmul_eq_mul]

-- For a zero-stage composite the only possible pair of transcripts agrees, for every input law.
example (D : ProbabilityMeasure Bool) :
    ((emptyComposite (X := Bool)).sharedSeedOutputLaw D : Measure (PUnit × PUnit))
      {p | p.1 ≠ p.2} = 0 := by
  have e : {p : PUnit × PUnit | p.1 ≠ p.2} = ∅ := by simp
  rw [e, measure_empty]

end Cslib.MachineLearning.PACLearning
