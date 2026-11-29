/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Seeded sample algorithms

An `m`-sample algorithm takes a seed and a sample indexed by `Fin m`, and gives a probability
law of outputs. Its one-run law defines accuracy; its shared-seed output pair law draws both
samples and any private randomness independently conditional on the seed.

## References

* Russell Impagliazzo, Rex Lei, Toniann Pitassi, and Jessica Sorrell,
  *Reproducibility in Learning*, STOC 2022, pp. 818–831, Definition 1.1
  (<https://arxiv.org/abs/2201.08430>). The kernel model extends their algorithm, which is
  deterministic given its sample and shared random string, to allow private randomness.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Cslib.MachineLearning.PACLearning

/-- **Sample algorithm with a shared seed.** On measurable spaces `X`, `Ω`, and `Y`, an
`m`-sample algorithm consists of a probability law on seeds and a Markov kernel giving an
output law on `Y` for every seed and every sample `Fin m → X`. For `m = 0` the sample is empty.
This is the model of Impagliazzo, Lei, Pitassi, and Sorrell, *Reproducibility in Learning*
(STOC 2022), Definition 1.1, with a kernel allowing additional private randomness. -/
structure SeededSampleAlgorithm (X Ω Y : Type*) [MeasurableSpace X] [MeasurableSpace Ω]
    [MeasurableSpace Y] (m : ℕ) where
  /-- **Seed law.** The probability measure from which the seed is drawn. -/
  seedLaw : ProbabilityMeasure Ω
  /-- **Output kernel.** The output law as a function of the seed and sample together. -/
  outputKernel : Kernel (Ω × (Fin m → X)) Y
  /-- **Normalization.** For every seed and sample the output measure is a probability measure. -/
  [isMarkovKernel : IsMarkovKernel outputKernel]

namespace SeededSampleAlgorithm

attribute [instance] isMarkovKernel

variable {X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Y] {m : ℕ}

/- Constructor equations for clients that do not reduce the model's projections. -/
theorem mk_seedLaw_outputKernel (π : ProbabilityMeasure Ω) (κ : Kernel (Ω × (Fin m → X)) Y)
    [IsMarkovKernel κ] :
    (SeededSampleAlgorithm.mk π κ).seedLaw = π ∧
      (SeededSampleAlgorithm.mk π κ).outputKernel = κ :=
  ⟨rfl, rfl⟩

/-- **Output law given a seed.** For each fixed seed, draw an `m`-sample i.i.d. from `D`
and then draw from `A.outputKernel` at that seed and sample. The resulting output laws
form a Markov kernel from the seed space to the output space. -/
noncomputable def outputLawGivenSeed (A : SeededSampleAlgorithm X Ω Y m)
    (D : ProbabilityMeasure X) : Kernel Ω Y :=
  A.outputKernel ∘ₖ (Kernel.id ×ₖ Kernel.const Ω (Measure.pi fun _ : Fin m => (D : Measure X)))

/-- **Normalization of the per-seed output law.** The conditional kernel gives a probability
measure on outputs at every seed. -/
instance isMarkovKernel_outputLawGivenSeed (A : SeededSampleAlgorithm X Ω Y m)
    (D : ProbabilityMeasure X) : IsMarkovKernel (A.outputLawGivenSeed D) := by
  unfold outputLawGivenSeed
  infer_instance

/-- **Evaluation at a fixed seed.** Restrict the output kernel to seed `ω` and apply it to the
law of `m` independent samples from `D`. -/
theorem outputLawGivenSeed_apply (A : SeededSampleAlgorithm X Ω Y m) (D : ProbabilityMeasure X)
    (ω : Ω) :
    A.outputLawGivenSeed D ω =
      A.outputKernel.sectR ω ∘ₘ Measure.pi (fun _ : Fin m => (D : Measure X)) := by
  rw [outputLawGivenSeed, Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
    Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
    lintegral_map (Kernel.measurable_coe _ hs) measurable_prodMk_left]
  simp only [Kernel.sectR_apply]

/-- **Single-run output law.** Draw a seed from `A.seedLaw` and, independently, `m` i.i.d.
examples from `D`, then draw from `A.outputKernel` at that seed and sample. -/
noncomputable def outputLaw (A : SeededSampleAlgorithm X Ω Y m) (D : ProbabilityMeasure X) :
    ProbabilityMeasure Y :=
  (A.outputKernel ∘ₘ (A.seedLaw : Measure Ω).prod
    (Measure.pi fun _ : Fin m => (D : Measure X))).toProbabilityMeasure

/-- **Output law as a kernel composition.** The single-run law is obtained by applying the output
kernel to the product of the seed law and the i.i.d. sample law. -/
theorem coe_outputLaw (A : SeededSampleAlgorithm X Ω Y m) (D : ProbabilityMeasure X) :
    (A.outputLaw D : Measure Y) =
      A.outputKernel ∘ₘ (A.seedLaw : Measure Ω).prod
        (Measure.pi fun _ : Fin m => (D : Measure X)) := by
  unfold outputLaw
  rfl

/-- **Averaging the per-seed output law.** Applying the conditional output kernel to the
seed law gives the same output distribution as a single run. -/
theorem coe_outputLaw_eq_comp_outputLawGivenSeed (A : SeededSampleAlgorithm X Ω Y m)
    (D : ProbabilityMeasure X) :
    (A.outputLaw D : Measure Y) = A.outputLawGivenSeed D ∘ₘ (A.seedLaw : Measure Ω) := by
  rw [coe_outputLaw, outputLawGivenSeed, ← Measure.comp_assoc,
    ← Measure.compProd_eq_comp_prod, Measure.compProd_const]

/-- **Shared-seed output pair law.** Draw one seed from `A.seedLaw`. Given that seed, draw two
independent `m`-samples from `D` and, given the seed and samples, draw independently from the two
output laws of `A`. This gives a probability measure on the ordered pair of outputs. -/
noncomputable def sharedSeedOutputLaw (A : SeededSampleAlgorithm X Ω Y m)
    (D : ProbabilityMeasure X) : ProbabilityMeasure (Y × Y) :=
  ((A.outputLawGivenSeed D ×ₖ A.outputLawGivenSeed D) ∘ₘ
    (A.seedLaw : Measure Ω)).toProbabilityMeasure

/-- **Shared-seed event probabilities.** The probability of a measurable set `s` of output pairs
is the seed average of its probability under two independent draws from the conditional output
law, which itself averages over the i.i.d. sample. -/
theorem sharedSeedOutputLaw_apply (A : SeededSampleAlgorithm X Ω Y m) (D : ProbabilityMeasure X)
    {s : Set (Y × Y)} (hs : MeasurableSet s) :
    (A.sharedSeedOutputLaw D : Measure (Y × Y)) s = ∫⁻ ω,
      ((A.outputLawGivenSeed D ω).prod (A.outputLawGivenSeed D ω)) s ∂(A.seedLaw : Measure Ω) := by
  change ((A.outputLawGivenSeed D ×ₖ A.outputLawGivenSeed D) ∘ₘ (A.seedLaw : Measure Ω)) s = _
  rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable]
  simp_rw [Kernel.prod_apply]

/-- **Accuracy over a distribution family.** For every `D ∈ 𝒟`, `good D` must be measurable
and the probability that a single run outputs outside `good D` must be at most `β : ℝ≥0∞`.
An empty family imposes no condition. -/
def IsAccurate (A : SeededSampleAlgorithm X Ω Y m) (𝒟 : Set (ProbabilityMeasure X))
    (good : ProbabilityMeasure X → Set Y) (β : ℝ≥0∞) : Prop :=
  ∀ D ∈ 𝒟, MeasurableSet (good D) ∧ (A.outputLaw D : Measure Y) (good D)ᶜ ≤ β

/-- **Family criterion for accuracy.** Accuracy at bound `β` is equivalent to measurability
of the acceptable set and a one-run probability of its complement of at most `β` on each member
of the family. -/
theorem isAccurate_iff (A : SeededSampleAlgorithm X Ω Y m) (𝒟 : Set (ProbabilityMeasure X))
    (good : ProbabilityMeasure X → Set Y) (β : ℝ≥0∞) :
    A.IsAccurate 𝒟 good β ↔
      ∀ D ∈ 𝒟, MeasurableSet (good D) ∧ (A.outputLaw D : Measure Y) (good D)ᶜ ≤ β :=
  Iff.rfl

/-- **Estimator accuracy.** A real-output algorithm estimates `τ D` with tolerance `ε : ℝ`
and failure bound `β` over `𝒟` when it is `β`-accurate for the closed acceptable interval
`[τ D - ε, τ D + ε]` at each `D`. Both endpoints are acceptable; for `ε < 0` the interval
is empty. -/
def IsEstimator (A : SeededSampleAlgorithm X Ω ℝ m) (𝒟 : Set (ProbabilityMeasure X))
    (τ : ProbabilityMeasure X → ℝ) (ε : ℝ) (β : ℝ≥0∞) : Prop :=
  A.IsAccurate 𝒟 (fun D => Set.Icc (τ D - ε) (τ D + ε)) β

/-- **Failure criterion for estimator accuracy.** The probability of missing the closed
acceptable interval must be at most `β` for every distribution in the family. -/
theorem isEstimator_iff (A : SeededSampleAlgorithm X Ω ℝ m) (𝒟 : Set (ProbabilityMeasure X))
    (τ : ProbabilityMeasure X → ℝ) (ε : ℝ) (β : ℝ≥0∞) :
    A.IsEstimator 𝒟 τ ε β ↔
      ∀ D ∈ 𝒟, (A.outputLaw D : Measure ℝ) (Set.Icc (τ D - ε) (τ D + ε))ᶜ ≤ β := by
  simp [IsEstimator, IsAccurate, measurableSet_Icc]

end SeededSampleAlgorithm
end Cslib.MachineLearning.PACLearning
