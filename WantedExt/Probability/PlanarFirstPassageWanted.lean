/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Percolation.PlanarFirstPassage

public section

open Filter MeasureTheory ProbabilityTheory
open ProbabilityTheory.PlanarFirstPassage
open scoped Topology

namespace MathlibExt.Probability.PlanarFirstPassageWanted

/-- Characterization of the planar first-passage model and the time-constant condition for a
specified seminorm `μ`. Weights are indexed by unoriented nearest-neighbour edges of `ℤ²`;
`passageTime` is the infimum of finite-walk weight sums, counting repeated traversals and
including the empty walk. For nonnegative weights its cost set is nonempty and bounded below.
The ray vertex is obtained by coordinatewise integer floor. Positivity off zero makes `μ`
a norm, with triangle inequality and absolute real homogeneity; each fixed direction has its
own almost-sure limit as real time tends to infinity. The limit shape is its unit sublevel set.
The common marginal `ν` can separately be `expMeasure 1` or `gammaMeasure shape rate` with
positive shape and rate, as in `ExponentialEnvironment` and `GammaEnvironment`.

Sources: [Planar model definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PlanarFirstPassage.lean#L18-L89)
and [Gamma model definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GammaPassage.lean#L13-L100). -/
theorem_wanted planarFirstPassage_iff (Ω : Type*) [MeasurableSpace Ω]
    (ν : Measure ℝ) (P : Measure Ω) (τ : Edge → Ω → ℝ) (μ : Seminorm ℝ Plane) :
    (IidEdgeLaw ν P τ ∧ IsTimeConstant P τ μ) ↔
      IsProbabilityMeasure P ∧
      (∀ e : Edge, Measurable (τ e)) ∧
      iIndepFun τ P ∧
      (∀ e : Edge, Measure.map (τ e) P = ν) ∧
      (∀ v : Plane, v ≠ 0 → 0 < μ v) ∧
      (∀ v w : Plane, μ (v + w) ≤ μ v + μ w) ∧
      (∀ (a : ℝ) (v : Plane), μ (a • v) = |a| * μ v) ∧
      (∀ v : Plane, ∀ᵐ ω ∂P,
        Tendsto (fun t : ℝ => passageTime (fun e => τ e ω) 0 (latticeFloor (t • v)) / t)
          atTop (𝓝 (μ v))) ∧
      limitShape μ = {v : Plane | μ v ≤ 1}

end MathlibExt.Probability.PlanarFirstPassageWanted
