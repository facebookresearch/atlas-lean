/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.PACLearning.ReplicableAlgorithms
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.Composition.MapComap

/-!
# Adaptive composition of replicable algorithms (wanted statement)

Replicable algorithms compose adaptively: a sequence of `k` adaptively chosen `ρ`-replicable
algorithms, each run on its own sample block with its own shared randomness and each chosen in
view of the earlier outputs, yields a transcript that is `O(kρ)`-replicable. The precise form
stated here gives stage `n` its own sample size `m n`, seed space `Ω n`, and replicability
bound `ρ n`: stage `n` is a Markov kernel jointly measurable in the transcript of the earlier
stages, its own seed, and its own sample block, and the adaptive composite of the first `k`
stages, on the sum of their sample sizes with the product seed law, is `(∑ n < k, ρ n)`-replicable
for the full transcript. For uniform `ρ` the bound is `kρ`, matching the `O(kρ)` transcript
bound.

The joint kernel is the measurable-choice formalization of "chosen in view of the earlier
outputs". Splitting the samples into independent i.i.d. blocks, the independence of the stages'
shared seeds, and the union bound over the `k` disagreement events (at some stage the earlier
outputs agree and the current algorithm disagrees) are the deferred proof inputs.

* M. Bun, M. Gaboardi, M. Hopkins, R. Impagliazzo, R. Lei, T. Pitassi, S. Sivakumar and
  J. Sorrell, *Stability is Stable: Connections between Replicability, Privacy, and Adaptive
  Generalization*, Proceedings of the 55th Annual ACM Symposium on Theory of Computing
  (STOC), 2023, Section 1.4, item 3 (<https://arxiv.org/abs/2303.12921>).
* R. Impagliazzo, R. Lei, T. Pitassi and J. Sorrell, *Reproducibility in Learning*,
  Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of Computing (STOC), 2022,
  Lemma A.7 of arXiv version 1 (<https://arxiv.org/abs/2201.08430v1>).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.PACLearning.SeededSampleAlgorithm

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe uY uΩ

/-- **Measurable equality on products.** The diagonal of a product space is measurable when
both factors have measurable equality: equality of pairs is the conjunction of the component
equalities, each the preimage of a factor diagonal under a measurable coordinate projection. -/
instance measurableEq_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableEq α] [MeasurableEq β] : MeasurableEq (α × β) := by
  refine ⟨?_⟩
  have hα : MeasurableSet {p : (α × β) × (α × β) | p.1.1 = p.2.1} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)
  have hβ : MeasurableSet {p : (α × β) × (α × β) | p.1.2 = p.2.2} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_fst)
      (measurable_snd.comp measurable_snd)
  have hset : Set.diagonal (α × β) =
      {p : (α × β) × (α × β) | p.1.1 = p.2.1} ∩
        {p : (α × β) × (α × β) | p.1.2 = p.2.2} :=
    Set.ext fun p => Set.mem_diagonal_iff.trans Prod.ext_iff
  rw [hset]
  exact hα.inter hβ

/-- **Second-stage algorithm at a fixed first-stage output.** For a joint second-stage kernel
`κ₂`, measurable in the first output, the seed, and the sample together, and an independent
seed law `π₂`, this is the `m₂`-sample algorithm run when the first stage outputs `a`. -/
noncomputable def secondStage
    {X Ω₂ Y₁ Y₂ : Type*} [MeasurableSpace X] [MeasurableSpace Ω₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] {m₂ : ℕ}
    (κ₂ : Kernel (Y₁ × (Ω₂ × (Fin m₂ → X))) Y₂) [IsMarkovKernel κ₂]
    (π₂ : ProbabilityMeasure Ω₂) (a : Y₁) : SeededSampleAlgorithm X Ω₂ Y₂ m₂ :=
  { seedLaw := π₂
    outputKernel := κ₂.comap (fun x : Ω₂ × (Fin m₂ → X) => (a, x)) measurable_prodMk_left }

/-- **Adaptive two-stage composite kernel (pair output).** Run `A₁` on the first seed
component and the first `m₁` samples, then the second stage on the second seed component,
the remaining `m₂` samples, and the first output, reporting the transcript pair. -/
noncomputable def adaptiveCompPairKernel
    {X Ω₁ Ω₂ Y₁ Y₂ : Type*} [MeasurableSpace X] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] {m₁ m₂ : ℕ}
    (A₁ : SeededSampleAlgorithm X Ω₁ Y₁ m₁)
    (κ₂ : Kernel (Y₁ × (Ω₂ × (Fin m₂ → X))) Y₂) :
    Kernel ((Ω₁ × Ω₂) × (Fin (m₁ + m₂) → X)) (Y₁ × Y₂) :=
  (A₁.outputKernel.comap
    (fun w : (Ω₁ × Ω₂) × (Fin (m₁ + m₂) → X) =>
      (w.1.1, fun i : Fin m₁ => w.2 (Fin.castAdd m₂ i)))
    (by measurability)).compProd
    (κ₂.comap
      (fun p : ((Ω₁ × Ω₂) × (Fin (m₁ + m₂) → X)) × Y₁ =>
        (p.2, p.1.1.2, fun j : Fin m₂ => p.1.2 (Fin.natAdd m₁ j)))
      (by measurability))

/-- **Normalization of the adaptive composite kernel.** The two-stage pair kernel gives a
probability measure on transcripts at every seed and sample. -/
instance isMarkovKernel_adaptiveCompPairKernel
    {X Ω₁ Ω₂ Y₁ Y₂ : Type*} [MeasurableSpace X] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] {m₁ m₂ : ℕ}
    (A₁ : SeededSampleAlgorithm X Ω₁ Y₁ m₁)
    (κ₂ : Kernel (Y₁ × (Ω₂ × (Fin m₂ → X))) Y₂) [IsMarkovKernel κ₂] :
    IsMarkovKernel (adaptiveCompPairKernel A₁ κ₂) := by
  unfold adaptiveCompPairKernel
  infer_instance

/-- **Adaptive two-stage composition (pair output).** Run `A₁` on the first `m₁` of `m₁ + m₂`
samples and the second stage `κ₂` on the remaining `m₂`, with the independent seed law `π₂`,
reporting the transcript pair. The seed law is the product of the stages' seed laws. -/
noncomputable def adaptiveCompPair
    {X Ω₁ Ω₂ Y₁ Y₂ : Type*} [MeasurableSpace X] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] {m₁ m₂ : ℕ}
    (A₁ : SeededSampleAlgorithm X Ω₁ Y₁ m₁)
    (κ₂ : Kernel (Y₁ × (Ω₂ × (Fin m₂ → X))) Y₂) [IsMarkovKernel κ₂]
    (π₂ : ProbabilityMeasure Ω₂) :
    SeededSampleAlgorithm X (Ω₁ × Ω₂) (Y₁ × Y₂) (m₁ + m₂) :=
  { seedLaw := ((A₁.seedLaw : Measure Ω₁).prod (π₂ : Measure Ω₂)).toProbabilityMeasure
    outputKernel := adaptiveCompPairKernel A₁ κ₂ }

/-- **Transcript of the first `k` stages.** The outputs of stages `0, …, k - 1` as nested
pairs, with the empty transcript `PUnit` at `k = 0`. Stage `n` takes values in `Y n`. -/
def transcript (Y : ℕ → Type uY) : ℕ → Type uY
  | 0 => PUnit
  | k + 1 => transcript Y k × Y k

/-- **Seed space of the first `k` stages.** Nested pairs of the stages' seed spaces, with
`PUnit` at `k = 0`. The composite draws its seed from the product of the stages' seed laws. -/
def compSeed (Ω : ℕ → Type uΩ) : ℕ → Type uΩ
  | 0 => PUnit
  | k + 1 => compSeed Ω k × Ω k

/-- **Sample count of the first `k` stages.** The sum of the stages' sample sizes; the
composite of the first `k` stages runs on this many i.i.d. samples, split into consecutive
blocks, one per stage. -/
def sampleSize (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sampleSize m k + m k

/-- **Product structure on transcripts.** Transcripts inherit a measurable space from the
stages' output spaces. -/
instance measurableSpace_transcript (Y : ℕ → Type uY) [∀ n, MeasurableSpace (Y n)] :
    ∀ k, MeasurableSpace (transcript Y k)
  | 0 => (inferInstance : MeasurableSpace PUnit)
  | k + 1 =>
    @Prod.instMeasurableSpace (transcript Y k) (Y k) (measurableSpace_transcript Y k)
      inferInstance

/-- **Product structure on composite seeds.** Composite seeds inherit a measurable space from
the stages' seed spaces. -/
instance measurableSpace_compSeed (Ω : ℕ → Type uΩ) [∀ n, MeasurableSpace (Ω n)] :
    ∀ k, MeasurableSpace (compSeed Ω k)
  | 0 => (inferInstance : MeasurableSpace PUnit)
  | k + 1 =>
    @Prod.instMeasurableSpace (compSeed Ω k) (Ω k) (measurableSpace_compSeed Ω k)
      inferInstance

/-- **Measurable equality on transcripts.** Transcripts inherit measurable equality from the
stages' output spaces. -/
instance measurableEq_transcript (Y : ℕ → Type uY) [∀ n, MeasurableSpace (Y n)]
    [∀ n, MeasurableEq (Y n)] : ∀ k, MeasurableEq (transcript Y k) :=
  fun k => Nat.rec (motive := fun k => MeasurableEq (transcript Y k))
    (inferInstance : MeasurableEq PUnit)
    (fun k ih =>
      @measurableEq_prod (transcript Y k) (Y k) (measurableSpace_transcript Y k)
        inferInstance ih inferInstance)
    k

/-- **Empty adaptive composite.** The zero-stage algorithm: both the seed and the (empty)
transcript are trivial, with Dirac laws. -/
noncomputable def emptyComposite {X : Type*} [MeasurableSpace X] :
    SeededSampleAlgorithm X PUnit PUnit 0 where
  seedLaw := (Measure.dirac PUnit.unit).toProbabilityMeasure
  outputKernel := Kernel.const _ (Measure.dirac PUnit.unit)

/-- **Adaptive composite of the first `k` stages.** Stage `n` runs on the `n`th sample block
with the `n`th seed component, in view of the transcript of the earlier stages; the seed law
is the product of the stages' seed laws and the output is the full transcript. The composite
of `k + 1` stages appends stage `k` to the `k`-stage composite by `adaptiveCompPair`. -/
noncomputable def adaptiveComp {X : Type*} [MeasurableSpace X]
    {Y : ℕ → Type uY} [∀ n, MeasurableSpace (Y n)]
    {Ω : ℕ → Type uΩ} [∀ n, MeasurableSpace (Ω n)] {m : ℕ → ℕ}
    (κ : ∀ n, Kernel (transcript Y n × (Ω n × (Fin (m n) → X))) (Y n))
    [∀ n, IsMarkovKernel (κ n)] (π : ∀ n, ProbabilityMeasure (Ω n)) :
    ∀ k, SeededSampleAlgorithm X (compSeed Ω k) (transcript Y k) (sampleSize m k)
  | 0 => emptyComposite
  | k + 1 => adaptiveCompPair (adaptiveComp κ π k) (κ k) (π k)

/-- **Cumulative replicability bound.** The sum of the first `k` stages' replicability bounds;
for uniform `ρ` this is `k • ρ`. -/
def boundSum (ρ : ℕ → ℝ≥0∞) : ℕ → ℝ≥0∞
  | 0 => 0
  | k + 1 => boundSum ρ k + ρ k

/-- **Adaptive composition of replicable algorithms.** Let stage `n`, for `n < k`, be a Markov
kernel `κ n` jointly measurable in the transcript of the earlier stages, its own seed, and its
own `m n`-sample block, with independent seed law `π n`, such that the pointwise algorithm
`secondStage (κ n) (π n) t` is `ρ n`-replicable over `𝒟` for every earlier transcript `t`.
Then the adaptive composite of the first `k` stages, on the sum of their sample sizes with the
product seed law, is `(∑ n < k, ρ n)`-replicable for the full transcript; for uniform `ρ` the
bound is `kρ`. The joint kernel is the measurable-choice formalization of "chosen in view of
the earlier outputs"; the `MeasurableEq` hypotheses are the standard measurability side
conditions (M. Bun, M. Gaboardi, M. Hopkins, R. Impagliazzo, R. Lei, T. Pitassi, S. Sivakumar
and J. Sorrell, *Stability is Stable*, STOC 2023, Section 1.4, item 3, via R. Impagliazzo,
R. Lei, T. Pitassi and J. Sorrell, *Reproducibility in Learning*, STOC 2022, Lemma A.7 of
arXiv version 1). -/
theorem_wanted isReplicable_adaptiveComp
    {X : Type*} [MeasurableSpace X]
    {Y : ℕ → Type uY} [∀ n, MeasurableSpace (Y n)] [∀ n, MeasurableEq (Y n)]
    {Ω : ℕ → Type uΩ} [∀ n, MeasurableSpace (Ω n)] {m : ℕ → ℕ}
    {κ : ∀ n, Kernel (transcript Y n × (Ω n × (Fin (m n) → X))) (Y n)}
    [∀ n, IsMarkovKernel (κ n)] {π : ∀ n, ProbabilityMeasure (Ω n)}
    (𝒟 : Set (ProbabilityMeasure X)) (ρ : ℕ → ℝ≥0∞) (k : ℕ)
    (h : ∀ n, n < k → ∀ t : transcript Y n,
      (secondStage (κ n) (π n) t).IsReplicable 𝒟 (ρ n)) :
    (adaptiveComp κ π k).IsReplicable 𝒟 (boundSum ρ k)

end Cslib.MachineLearning.PACLearning.SeededSampleAlgorithm
