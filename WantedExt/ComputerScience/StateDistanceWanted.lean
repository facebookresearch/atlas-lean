/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.TotalVariationDistance
public import Mathlib.Data.List.FinRange
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
open MathlibExt.Probability.TotalVariationDistance

namespace MathlibExt.Probability.StateDistance

/-- The output law after applying `K 0`, ..., `K (t - 1)` to the initial law `μ`. -/
noncomputable def loopLaw {Ω : Type*} [MeasurableSpace Ω] {t : ℕ}
    (μ : ProbabilityMeasure Ω) (K : Fin t → Kernel Ω Ω)
    [∀ i, IsMarkovKernel (K i)] : ProbabilityMeasure Ω :=
  (List.finRange t).foldl (fun ν i =>
    ⟨K i ∘ₘ (ν : Measure Ω), inferInstance⟩) μ

/-- **State distance accumulates additively along probabilistic loops.** On an arbitrary
measurable state space, let `K i` and `K' i` be Markov kernels whose statistical distance
at every state is at most `ε i`. For every initial probability law `μ`, the distance between
their output laws after `t` steps is at most the sum of the stepwise errors.

The pointwise hypothesis `hclose` expresses the uniform bound on each loop body.
The indices `0, ..., t - 1` represent the first through the last loop bodies in order.
Taking `ε i = ε₀` gives the bound `t * ε₀` for a bounded adaptive iteration. The state can
include the entire history and an absorbing stopped state; no independence is assumed.

Source: S. P. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer
Science 7(1–3), 2012. -/
theorem_wanted probabilisticLoop_distance_le_sum {Ω : Type*} [MeasurableSpace Ω] {t : ℕ}
    (μ : ProbabilityMeasure Ω) (K K' : Fin t → Kernel Ω Ω)
    [∀ i, IsMarkovKernel (K i)] [∀ i, IsMarkovKernel (K' i)] (ε : Fin t → ℝ)
    (hclose : ∀ i x, totalVariationDist (K i x) (K' i x) ≤ ε i) :
    totalVariationDist (loopLaw μ K : Measure Ω) (loopLaw μ K' : Measure Ω) ≤ ∑ i, ε i

end MathlibExt.Probability.StateDistance

end
