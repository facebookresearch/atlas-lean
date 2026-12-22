/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.CoordinatedWrightFisher.Threshold
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import MathlibExt.Probability.MarkovSemigroupProjective

/-! # Markov laws, active coefficient orbits and moment recursion -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped unitInterval NNReal ENNReal ProbabilityTheory Topology
open MathlibExt.Probability.MarkovSemigroupProjective (finiteChainLaw)

@[expose] public section

namespace Domains.Biology.PopulationGenetics.CoordinatedWrightFisher

/-- Reachability by finitely many events of strictly positive rate. This does not
include formal branching operations whose rates vanish in the chosen model.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, (2.6), Definition 2.1 and Proposition 2.3](https://arxiv.org/abs/2407.01242v2). -/
inductive Reachable (P : Model) (v : Coeff) : Coeff → Prop
  | refl : Reachable P v v
  | step {w : Coeff} (h : Reachable P v w) (e : Event) (he : e ∈ events P w.1)
      (hr : 0 < eventRate P w.1 e) : Reachable P v (applyEvent P w e)

/-- Transition kernels of a conservative time-homogeneous Markov process.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, §2 and Definition 2.1](https://arxiv.org/abs/2407.01242v2). -/
structure MarkovLaw (S : Type*) [MeasurableSpace S] where
  /-- Transition kernel after a nonnegative elapsed time. -/
  transition : ℝ≥0 → Kernel S S
  /-- No mass is lost at any finite time. -/
  markov : ∀ t, IsMarkovKernel (transition t)
  /-- Starting state at time zero. -/
  zero : transition 0 = Kernel.id
  /-- Chapman–Kolmogorov identity, applying `s` first. -/
  add : ∀ s t, transition (s + t) = transition t ∘ₖ transition s

/-- The forward law is identified by Dynkin's generator equation for smooth tests,
using the full jump-diffusion generator and all nonnegative times.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, equation (2.1) and §4.2](https://arxiv.org/abs/2407.01242v2). -/
def IsForwardLaw (P : Model) (K : MarkovLaw I) : Prop :=
  ∀ (f : ℝ → ℝ), ContDiff ℝ 2 f → ∀ (x : I) (t : ℝ), 0 ≤ t →
    HasDerivWithinAt (fun s => ∫ y : I, f y ∂(K.transition s.toNNReal x))
      (∫ y : I, forwardGenerator P f y ∂(K.transition t.toNNReal x)) (Ici 0) t

/-- The Bernstein chain stays in its positive-rate orbit and its transition rates
act on bounded measurable tests by the coefficient generator.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Definition 2.1 and §4.2](https://arxiv.org/abs/2407.01242v2). -/
structure IsDualLaw (P : Model) (K : MarkovLaw Coeff) : Prop where
  /-- Each transition law stays in the countable reachable set of its starting vector. -/
  orbit : ∀ v t, ∀ᵐ w ∂K.transition t v, Reachable P v w
  /-- Right generator at time zero for bounded measurable tests. -/
  derivative : ∀ g : Coeff → ℝ, Measurable g → (∃ C : ℝ, ∀ v, |g v| ≤ C) → ∀ v,
    HasDerivWithinAt (fun t : ℝ => ∫ w, g w ∂(K.transition t.toNNReal v))
      (dualGenerator P g v) (Ici 0) 0

/-- A sample-path realization of a Markov law. Matching every ordered finite-time
law specifies the joint distributions, not just the marginal at each time. Limits
below are required on such realizations, not on arbitrary coordinate representatives.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, §2 and Definition 2.1](https://arxiv.org/abs/2407.01242v2). -/
structure Realizes {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    (K : MarkovLaw S) (X : S → ℝ≥0 → Ω → S) (law : S → Measure Ω) : Prop where
  /-- Each starting state has a probability law on the sample space. -/
  probability : ∀ s, IsProbabilityMeasure (law s)
  /-- Coordinate observables are measurable. -/
  measurable : ∀ s t, Measurable (X s t)
  /-- Ordered finite collections of times have the Markov joint law. -/
  finite_laws : ∀ s (n : ℕ) (ts : Fin n → ℝ≥0), Monotone ts →
    Measure.map (fun ω i => X s (ts i) ω) (law s) = finiteChainLaw K.transition s 0 ts

/-- Forward sample paths are right continuous and have left limits at positive times.
This avoids imposing almost-sure limits on versions with arbitrary time modifications.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, equation (2.1)](https://arxiv.org/abs/2407.01242v2). -/
def CadlagPath (f : ℝ≥0 → I) : Prop :=
  (∀ t, ContinuousWithinAt f (Ici t) t) ∧
    ∀ t > 0, ∃ a, Tendsto f (𝓝[Iio t] t) (𝓝 a)

/-- Coefficient paths are right continuous in the discrete sense: they are locally
constant immediately to the right of each time. This is the jump-chain version.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Definition 2.1 and Lemma 4.4](https://arxiv.org/abs/2407.01242v2). -/
def RightStep (f : ℝ≥0 → Coeff) : Prop :=
  ∀ t, ∃ δ > 0, ∀ s ∈ Ico t (t + δ), f s = f t

/-- A probability measure is invariant if every transition kernel leaves it unchanged.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Proposition 2.3 and Theorem 2.6](https://arxiv.org/abs/2407.01242v2). -/
def Invariant {S : Type*} [MeasurableSpace S] (K : MarkovLaw S) (m : Measure S) : Prop :=
  IsProbabilityMeasure m ∧ ∀ t, m.bind (K.transition t) = m

/-- The stationary moment of `x^i(1-x)^j` obtained by binomial expansion.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Proposition 2.7](https://arxiv.org/abs/2407.01242v2).

The expression uses integer powers and binomial coefficients instead of factorial ratios. -/
noncomputable def mixedMoment (m : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ q ∈ Finset.range (j + 1), (j.choose q : ℝ) * (-1 : ℝ) ^ q * m (i + q)

/-- Moment functional for the event image of the last-coordinate sample polynomial.
Neutral merger replaces its degree by `n-k+1`. Forced type A contributes zero;
forced type a removes the forced factors. Environmental pairs favoring type a give
`x^n(2-x)^k`, while pairs favoring type A give `x^(n+k)`.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Proposition 2.7 and §5.3](https://arxiv.org/abs/2407.01242v2).

The values are the binomial-expansion form of the coefficients in (2.13). -/
noncomputable def eventMoment (P : Model) (m : ℕ → ℝ) (n : ℕ) : Event → ℝ
  | .coal k => m (n - k + 1)
  | .select l => ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) * (P.color l j : ℝ) *
      mixedMoment m (n - 1 + j) (l - j)
  | .force b k => if b then m (n - k) else 0
  | .pair true k => ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * (2 : ℝ) ^ (k - j) * (-1 : ℝ) ^ j * m (n + j)
  | .pair false k => m (n + k)

/-- Stationary linear moment equation in event-sum form. Moving the `m n` terms to
the other side gives (2.13), without dividing by a potentially zero rate.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Proposition 2.7 and equation (2.13)](https://arxiv.org/abs/2407.01242v2). -/
def MomentBalance (P : Model) (m : ℕ → ℝ) (n : ℕ) : Prop :=
  (∑ e ∈ events P n, eventRate P n e * (eventMoment P m n e - m n)) = 0

end Domains.Biology.PopulationGenetics.CoordinatedWrightFisher
