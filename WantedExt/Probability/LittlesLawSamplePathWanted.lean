/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.QueueOccupancyArea

/-! # The sample-path form of Little's law -/

open Filter MeasureTheory
open scoped BigOperators Topology

namespace WantedExt.Probability.LittlesLawSamplePathWanted

/-- For nonnegative, nondecreasing arrival times `a` tending to infinity, and nonnegative
sojourn times `w`, suppose the arrival count by time `t` divided by `t` tends to `rate` and
that the average of the first `n` sojourn times (indices `0` through `n - 1`) tends to `avg`.
Then the integral of the number in the system over `[0,t]`, divided by `t`, tends to
`rate * avg`.

An arrival at time zero counts, and tied arrivals count separately. Customer `i` is present
on `[a i, a i + w i)`, so a zero sojourn contributes nothing to the occupancy. The statement
requires no ordering of departure times, no stochastic assumptions, and no positive lower
bound on the limiting arrival rate. It uses the counting conventions of
`MetaMathlibExt.integral_queueOccupancy_eq_and_bounds`.

Source: Karl Sigman, [*Notes on Little's Law*][sigman] (2009), §1.1, Theorem 1.1 and its proof.

[sigman]: https://www.columbia.edu/~ks20/stochastic-I/stochastic-I-LL.pdf -/
public theorem_wanted littles_law_sample_path {a w : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hma : Monotone a) (haTop : Tendsto a atTop atTop)
    (hw : ∀ i, 0 ≤ w i) {rate avg : ℝ}
    (hRate : Tendsto (fun t : ℝ => ({i : ℕ | a i ≤ t}.ncard : ℝ) / t) atTop (𝓝 rate))
    (hAvg : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, w i) / (n : ℝ)) atTop (𝓝 avg)) :
    Tendsto (fun t : ℝ =>
      (∫ s in (0 : ℝ)..t, ({i : ℕ | a i ≤ s ∧ s < a i + w i}.ncard : ℝ)) / t)
      atTop (𝓝 (rate * avg))

end WantedExt.Probability.LittlesLawSamplePathWanted
