/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Order.Filter.Extr
public import MathlibExt.Dynamics.Ergodic.BernoulliLawOfLargeNumbers

/-!
# Consistency of sample average approximation over finitely many decisions
-/

@[expose] public section

namespace WantedExt.Geometry.SampleAverageApproximationWanted

open MeasureTheory Filter Topology

/-- **Consistency of sample average approximation over finitely many decisions.** For a finite,
nonempty decision type `X` and real costs `C x` integrable under the probability law `p`, the
population objective `f` is the expected cost and `fhat n ω` averages the first `n` observations.
Under the canonical product measure, the coordinates `ω i` are independent with common law `p`.
On the same almost-sure set of paths, the maximum absolute objective error tends to zero and,
for all sufficiently large sample sizes, every empirical minimizer is a population minimizer.
The norm on `X → ℝ` is the maximum absolute coordinate value. Samples are indexed from zero;
the value at sample size zero does not affect these asymptotic conclusions.

This is an unproved statement. Source: A. Shapiro, D. Dentcheva and A. Ruszczyński,
*Lectures on Stochastic Programming: Modeling and Theory*, SIAM, 2009, §5.3.1, finite feasible
set; the eventual optimizer inclusion follows from the finite-set comparison of objective gaps.
The coordinate strong law is
`MathlibExt.Dynamics.Ergodic.BernoulliLawOfLargeNumbers.tendsto_average_coordinates_ae`. -/
theorem_wanted ae_finite_sample_average_consistency
    {X S : Type*} [Fintype X] [Nonempty X] [MeasurableSpace S]
    (p : Measure S) [IsProbabilityMeasure p] (C : X → S → ℝ)
    (hC : ∀ x, Integrable (C x) p) :
    let f : X → ℝ := fun x => ∫ s, C x s ∂p
    let fhat (n : ℕ) (ω : ℕ → S) (x : X) :=
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, C x (ω i)
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => p),
      Tendsto (fun n => ‖fhat n ω - f‖) atTop (𝓝 0) ∧
        ∀ᶠ n in atTop,
          {x | IsMinOn (fhat n ω) Set.univ x} ⊆ {x | IsMinOn f Set.univ x}

end WantedExt.Geometry.SampleAverageApproximationWanted
