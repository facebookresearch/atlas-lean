/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.SystemsBiology.PoissonMRNACellCycle
public import MathlibExt.Probability.Distributions.CompoundCountLaw
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# The joint mRNA and protein transition before replication

A transcript of age `t` and lifetime `L` contributes the pair `(1{L>t}, Z)`, where conditional
on `L`, the number of translations `Z` is Poisson with mean `k min(t,L)`. The old transcripts
use age `t`; conditional on the number of newly transcribed molecules, their ages are uniform
on `[0,t]`. Existing proteins are carried forward without degradation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal unitInterval ProbabilityTheory

namespace SystemsBiology.ReplicatingCellCycle

/-- Given nonnegative age `t`, lifetime `l`, and translation rate `k ≥ 0`, return the survivor
indicator `1{t<l}` and an independent Poisson draw conditional on the lifetime, of mean
`k min(t,max(l,0))`. The extension at negative `l` has zero translation time.

Sources: derived from the independent degradation and translation clocks of Cloez et al.,
*Probabilistic and Piecewise Deterministic models in Biology*, §4.1, arXiv:1706.09163v1. -/
noncomputable def translationMark (k : ℝ≥0) : Kernel (ℝ≥0 × ℝ) (ℕ × ℕ) where
  toFun v := if (v.1 : ℝ) < v.2 then
    (poissonMeasure (k * min v.1 v.2.toNNReal)).map (Prod.mk 1)
    else (poissonMeasure (k * min v.1 v.2.toNNReal)).map (Prod.mk 0)
  measurable' := by
    have h : Measurable (fun v : ℝ≥0 × ℝ => poissonMeasure (k * min v.1 v.2.toNNReal)) :=
      measurable_poissonMeasure.comp (by fun_prop)
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_snd)
      ((Measure.measurable_map _ (measurable_prodMk_left)).comp h)
      ((Measure.measurable_map _ (measurable_prodMk_left)).comp h)

/-- For every nonnegative translation rate, the marked output at every age and lifetime is a
probability distribution on the two counts.

Sources: normalization of the Poisson law and its measurable pushforwards. -/
instance (k : ℝ≥0) : IsMarkovKernel (translationMark k) := by
  constructor
  intro v
  change IsProbabilityMeasure (if _ then _ else _)
  split <;> apply Measure.isProbabilityMeasure_map <;> fun_prop

/-- For a cycle with degradation rate `σ > 0` and translation rate `k ≥ 0`, the packet from one
mRNA of age `t ≥ 0` is obtained by first drawing its lifetime `L ~ Exp(σ)` and then drawing
the joint survivor and translation counts from `translationMark k (t,L)`.

Sources: Cloez et al., §4.1, arXiv:1706.09163v1; the independent-molecule construction is
derived here from its reaction clocks. -/
noncomputable def transcriptKernel (c : SystemsBiology.ReplicatingCellCycle) (k : ℝ≥0) :
    Kernel ℝ≥0 (ℕ × ℕ) :=
  translationMark k ∘ₖ (Kernel.id ×ₖ Kernel.const ℝ≥0 (expMeasure c.degradation))

/-- The single-transcript packet is a probability kernel at every age because degradation
has strictly positive rate and the conditional translation count is Poisson.

Sources: normalization of exponential and Poisson laws. -/
instance (c : SystemsBiology.ReplicatingCellCycle) (k : ℝ≥0) :
    IsMarkovKernel (transcriptKernel c k) := by
  let := isProbabilityMeasure_expMeasure (by exact_mod_cast c.degradation_pos : 0 < (c.degradation : ℝ))
  unfold transcriptKernel
  infer_instance

/-- The age-averaged packet from one immigrant at age `t ≥ 0`, for `σ > 0` and translation
rate `k ≥ 0`: apply the transcript kernel at age `tU`, with `U` uniform on the unit interval.
This definition also works at `t=0`.

Sources: uniform arrival times conditional on the count of a homogeneous Poisson process;
Cloez et al., §4.1, arXiv:1706.09163v1. -/
noncomputable def immigrantMarkLaw (c : SystemsBiology.ReplicatingCellCycle) (k t : ℝ≥0) :
    Measure (ℕ × ℕ) :=
  c.transcriptKernel k ∘ₘ (volume : Measure I).map (fun u : I => t * unitInterval.toNNReal u)

/-- The immigrant mark law at any nonnegative observation time and translation rate is a
probability measure for a cycle with positive degradation rate.

Sources: composition of a probability law with a Markov kernel. -/
instance (c : SystemsBiology.ReplicatingCellCycle) (k t : ℝ≥0) :
    IsProbabilityMeasure (c.immigrantMarkLaw k t) := by
  let := Measure.isProbabilityMeasure_map (μ := (volume : Measure I))
    (show AEMeasurable (fun u : I => t * unitInterval.toNNReal u) volume by fun_prop)
  unfold immigrantMarkLaw
  infer_instance

/-- Count-sum kernel: conditional on `n : ℕ`, return the sum of `n` independent packets of
count-pair law `μ`; for zero packets return `(0,0)`.

Sources: compound sums of independent marks, derived here. -/
noncomputable def packetSumKernel (μ : Measure (ℕ × ℕ)) : Kernel ℕ (ℕ × ℕ) :=
  Kernel.ofFunOfCountable (countSumLaw μ)

/-- For probability packet law `μ`, sums of any number of independent packets give a Markov
kernel, including the empty sum.

Sources: normalization of finite convolution powers. -/
instance (μ : Measure (ℕ × ℕ)) [IsProbabilityMeasure μ] : IsMarkovKernel (packetSumKernel μ) :=
  ⟨fun n => inferInstanceAs (IsProbabilityMeasure (countSumLaw μ n))⟩

/-- The pre-replication transition from a deterministic birth state `(m,p)` over duration
`t ≥ 0`, for nonnegative transcription `λ`, translation `k` and positive degradation `σ`.
Carry `p` proteins forward, add the independent packets of the `m` starting transcripts, then
add the packets of a Poisson(`λt`) number of independently uniform-age immigrants.

Sources: independent-molecule construction from the reaction clocks in Cloez et al., §4.1,
arXiv:1706.09163v1. -/
noncomputable def translationKernel (c : SystemsBiology.ReplicatingCellCycle) (k t : ℝ≥0) :
    Kernel (ℕ × ℕ) (ℕ × ℕ) := Kernel.ofFunOfCountable fun z =>
  Measure.dirac (0, z.2) ∗ countSumLaw (c.transcriptKernel k t) z.1 ∗
    (packetSumKernel (c.immigrantMarkLaw k t) ∘ₘ poissonMeasure (c.transcription * t))

/-- For every duration and nonnegative translation rate, the transition from every birth state
is a probability law, including zero transcription and zero initial counts.

Sources: the independent convolution and mixture construction above. -/
instance (c : SystemsBiology.ReplicatingCellCycle) (k t : ℝ≥0) :
    IsMarkovKernel (translationKernel c k t) := by
  constructor
  intro z
  change IsProbabilityMeasure (Measure.dirac (0, z.2) ∗ countSumLaw (c.transcriptKernel k t) z.1 ∗
    (packetSumKernel (c.immigrantMarkLaw k t) ∘ₘ poissonMeasure (c.transcription * t)))
  infer_instance

/-- Given a joint newborn count law `B`, the joint law at time `t ≥ 0` is its mixture of
`translationKernel` transitions. For `0 ≤ t < R` this is the one-copy phase of the cell cycle;
using it at later times instead continues the one-copy transcription rate without replication.

Sources: Cloez et al., §4.1, arXiv:1706.09163v1; conditional marked-molecule construction
derived here. -/
noncomputable def translationLaw (c : SystemsBiology.ReplicatingCellCycle) (k t : ℝ≥0)
    (B : Measure (ℕ × ℕ)) : Measure (ℕ × ℕ) := c.translationKernel k t ∘ₘ B

/-- A joint newborn probability law gives a joint count probability law after the translation
transition for every nonnegative duration and translation rate.

Sources: normalization of Markov kernel composition. -/
instance (c : SystemsBiology.ReplicatingCellCycle) (k t : ℝ≥0) (B : Measure (ℕ × ℕ))
    [IsProbabilityMeasure B] : IsProbabilityMeasure (c.translationLaw k t B) := by
  unfold translationLaw
  infer_instance

end SystemsBiology.ReplicatingCellCycle
