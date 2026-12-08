/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.Ergodic.MeanErgodicFlow

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology
open MathlibExt.Dynamics.Ergodic.MeanErgodicFlow

namespace MathlibExt.Dynamics.MeanErgodicFlowWanted

/-- **Mean ergodic theorem for measure-preserving flows.** On a probability space, let `F`
be a jointly measurable real flow with measure-preserving time maps and continuous Koopman
orbits in real `L²`. Its Bochner time averages converge in `L²` to the orthogonal projection
onto the closed subspace fixed by every real time map. The flow is ergodic if and only if
this subspace consists exactly of constants, if and only if the projection of every observable
is the constant given by its space integral. `F.IsErgodic` uses the equivalent null-or-conull
criterion for measurable sets invariant modulo null sets under every time map.

J. von Neumann, "Proof of the Quasi-Ergodic Hypothesis", PNAS 18 (1932), 70–82,
https://doi.org/10.1073/pnas.18.1.70; B. O. Koopman, "Hamiltonian Systems and Transformation
in Hilbert Space", PNAS 17 (1931), 315–318, https://doi.org/10.1073/pnas.17.5.315. -/
theorem_wanted mean_ergodic_flow {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (F : MeasurePreservingFlow X μ)
    (hcontinuous : ∀ f : Lp ℝ 2 μ, Continuous (fun t : ℝ => F.koopmanAt t f)) :
    (∀ f : Lp ℝ 2 μ,
      Tendsto (F.timeAverage f) atTop (𝓝 (F.invariants.starProjection f))) ∧
    (F.IsErgodic ↔ ∀ f : Lp ℝ 2 μ,
      f ∈ F.invariants ↔ ∃ c : ℝ, f = Lp.const 2 μ c) ∧
    (F.IsErgodic ↔ ∀ f : Lp ℝ 2 μ,
      F.invariants.starProjection f = Lp.const 2 μ (∫ x, f x ∂μ))

end MathlibExt.Dynamics.MeanErgodicFlowWanted
