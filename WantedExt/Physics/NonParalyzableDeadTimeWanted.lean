/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Non-paralyzable dead-time correction -/

open Filter Topology Set

namespace WantedExt.Physics

/-- Let `τ > 0` be the dead time that follows every recorded event, and let the recorded rate of a
steady Poisson stream of true rate `n ≥ 0` be `m n = n / (1 + n * τ)`, where events arriving during
a dead interval are lost and do not extend it. Rates and `1 / τ` have the same unit (counts per
unit time). Then:

1. `m` is strictly increasing on `[0, ∞)`, `m 0 = 0`, `m n < 1 / τ` for every `n ≥ 0`, and `m n`
   tends to `1 / τ` as `n → ∞`;
2. `m` maps `[0, ∞)` bijectively onto `[0, 1 / τ)`, the true rate is recovered from the recorded
   rate by `n = m n / (1 - m n * τ)`, and for every `0 ≤ r < 1 / τ` the rate `r / (1 - r * τ)` is
   nonnegative with recorded rate `r`;
3. for `n > 0` the fraction of events lost is `(n - m n) / n = n * τ / (1 + n * τ)`, which equals
   the fraction `m n * τ` of the time that the counter is dead.

Source: Y. Chen and M. Mecklenburg, *An Improved Paralyzable Detector Model*, arXiv:2603.23540v2
(2026), Eq. (1) and the discussion of the non-paralyzable model. -/
public theorem_wanted nonParalyzable_deadTime {τ : ℝ} (hτ : 0 < τ) :
    let m : ℝ → ℝ := fun n => n / (1 + n * τ)
    (StrictMonoOn m (Ici 0) ∧ m 0 = 0 ∧ (∀ n ∈ Ici (0 : ℝ), m n < 1 / τ) ∧
      Tendsto m atTop (𝓝 (1 / τ))) ∧
    (BijOn m (Ici 0) (Ico 0 (1 / τ)) ∧ (∀ n ∈ Ici (0 : ℝ), n = m n / (1 - m n * τ)) ∧
      ∀ r ∈ Ico (0 : ℝ) (1 / τ), 0 ≤ r / (1 - r * τ) ∧ m (r / (1 - r * τ)) = r) ∧
    ∀ n : ℝ, 0 < n → (n - m n) / n = n * τ / (1 + n * τ) ∧ n * τ / (1 + n * τ) = m n * τ

end WantedExt.Physics
