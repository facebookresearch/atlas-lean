/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.PositiveOperatorKernel

/-!
# Small-time stochastic continuity on compact state spaces

Strong convergence to the identity on continuous observables controls the
probability that a representing Markov kernel moves far from its starting point.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal
open MathlibExt.Probability.PositiveOperatorKernel

namespace MathlibExt.Probability.CompactFellerStochasticContinuity

variable {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]

/-- **Uniform small-time kernel tails on a compact state space.** Let `T t` be a family of
positive unital operators on `C(E, ℝ)` that converges strongly to the identity as `t → 0`.
For each `ε > 0` and `η > 0`, the representing kernels have mass at most `η` outside the
open `ε`-ball around their starting state for all sufficiently small times, uniformly in
that state. The limit uses the full neighborhood filter at zero, so it also forces
`T 0 f = f` for every `f`. No semigroup law is needed for this bound.

Use a finite cover by `ε / 4`-balls. For each center choose a continuous cutoff in `[0, 1]`
that is zero at distances at most `ε / 4` and one at distances at least `3 * ε / 4`.
The cutoff for a ball containing `x` dominates the indicator of `{y | ε ≤ dist x y}` and
vanishes at `x`. Its integral against the representing kernel equals its image under `T t`
evaluated at `x`, which is bounded above by the uniform norm of its change under `T t`.
Strong convergence controls the finitely many cutoffs simultaneously. -/
theorem_wanted uniform_small_time_tail
    (T : ℝ≥0 → (C(E, ℝ) →P[ℝ] C(E, ℝ)))
    (hunit : ∀ t, T t 1 = 1)
    (hstrong : ∀ f : C(E, ℝ), Tendsto (fun t => T t f) (𝓝 0) (𝓝 f))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ≥0, (t : ℝ) < δ → ∀ x : E,
      (markovKernelOfPositiveOperator (T t) (hunit t) x) {y | ε ≤ dist x y} ≤
        ENNReal.ofReal η

end MathlibExt.Probability.CompactFellerStochasticContinuity
