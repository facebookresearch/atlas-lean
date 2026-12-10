/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.QueueOccupancyArea

/-! # Area under the number-in-system path with an initial backlog -/

open MeasureTheory
open scoped BigOperators

namespace WantedExt.Probability

/-- For finitely many customers with real arrival times `a` and departure times `d`,
where `a i ≤ d i`, the integral of the number present over `[0,T]`, for `T ≥ 0`, is
the sum of the lengths of their stays clipped to this window. Customer `i` is present
when `a i ≤ s ∧ s < d i`; arrivals before zero are allowed and overlapping stays
count separately. If every arrival is nonnegative, the sum equals the sum of
`min (d i - a i) (T - a i)` over customers arriving by `T`.

The empty population, zero-length stays, and `T = 0` are allowed. No ordering or
stochastic assumptions are required, and no Little's-law limit is asserted.
The nonnegative-arrival identity is the prerequisite
`MetaMathlibExt.integral_queueOccupancy_eq_and_bounds`; finite indexing and arrivals
before zero extend that identity.

Source: Karl Sigman, [*Notes on Little's Law*][sigman] (2009), equations (7)–(12),
for nonnegative arrivals.

[sigman]: https://www.columbia.edu/~ks20/stochastic-I/stochastic-I-LL.pdf -/
public theorem_wanted integral_queueOccupancy_with_initial_backlog {ι : Type*} [Fintype ι]
    (a d : ι → ℝ) (had : ∀ i, a i ≤ d i) {T : ℝ} (hT : 0 ≤ T) :
    (∫ s in (0 : ℝ)..T, ({i | a i ≤ s ∧ s < d i}.ncard : ℝ)) =
      (∑ i, max 0 (min (d i) T - max (a i) 0)) ∧
    ((∀ i, 0 ≤ a i) → (∑ i, max 0 (min (d i) T - max (a i) 0)) =
      ∑ i with a i ≤ T, min (d i - a i) (T - a i))

end WantedExt.Probability
