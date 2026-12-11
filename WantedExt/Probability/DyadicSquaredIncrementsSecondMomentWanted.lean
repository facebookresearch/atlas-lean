/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Filtration

open MeasureTheory
open scoped BigOperators NNReal

namespace WantedExt.Probability.DyadicSquaredIncrementsSecondMoment

public noncomputable def dyadicQuadVar {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range ⌈(T : ℝ) * 2 ^ n⌉₊,
    (M (min T (((j : ℝ≥0) + 1) / 2 ^ n)) ω - M (min T ((j : ℝ≥0) / 2 ^ n)) ω) ^ 2

/-- **Uniform second-moment bound for dyadic squared increments.** Let `M` be a real martingale
with continuous paths for a filtration `ℱ` satisfying the usual conditions (completeness
`ℱ.IsComplete μ` and right-continuity `ℱ.IsRightContinuous`), with `M 0 = 0` almost surely
and `|M t| ≤ K` for every `t ≥ 0` outside a single null set, where `0 < K`. For `n : ℕ`
and `T ≥ 0`, the dyadic quadratic sum `Q_T^n` (`dyadicQuadVar M T n`) adds the squared
increments of `M` over the `⌈T * 2 ^ n⌉` mesh-`2 ^ -n` intervals meeting `[0, T]`, the last
one truncated at `T`; every further term vanishes. Then `E[(Q_T^n) ^ 2] ≤ 48 * K ^ 4` on the
probability space carrying `M`.

Source: Dexter Chua, *Part III — Stochastic Calculus and Applications*, §2.4, Quadratic
variation
(https://dec41.user.srcf.net/h/III_L/stochastic_calculus_and_applications/2_4),
proof of the bounded-martingale case, second-moment estimate, whose sum runs over the
untruncated grid up to `⌈2 ^ n * T⌉ * 2 ^ -n`; the bound for the grid truncated at `T` is
derived here by the same calculation. -/
public theorem_wanted Martingale.dyadic_squared_increments_second_moment_le
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {M : ℝ≥0 → Ω → ℝ} (K : ℝ) (T : ℝ≥0) (n : ℕ)
    (hM : Martingale M ℱ μ)
    (hcomplete : ℱ.IsComplete μ)
    (hright : ℱ.IsRightContinuous)
    (hcont : ∀ ω, Continuous fun t ↦ M t ω)
    (h0 : ∀ᵐ ω ∂μ, M 0 ω = 0)
    (hK : 0 < K)
    (hbound : ∀ᵐ ω ∂μ, ∀ t, |M t ω| ≤ K) :
    ∫ ω, (dyadicQuadVar M T n ω) ^ 2 ∂μ ≤ 48 * K ^ 4

end WantedExt.Probability.DyadicSquaredIncrementsSecondMoment
