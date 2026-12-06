/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.ParticleBalances.AggregationBreakage

@[expose] public section

namespace WantedExt.Chemistry.ExplicitEulerPositivityWanted

open Chemistry.ParticleBalances

/-- **Positivity of an explicit Euler step.** For a nonnegative state on `Fin M`, a
nonnegative kernel and breakage rates, and nonnegative daughter coefficients for active
parents, the explicit Euler update preserves nonnegativity whenever `Δt ≥ 0` and
`Δt * aggregationBreakageLoss n K b k ≤ 1` for every bin `k`. Gain and per-particle loss
are evaluated at the same state `n`. The update equals
`(1 - Δt * aggregationBreakageLoss n K b k) * n k + Δt * aggregationBreakageGain n K b d k`.
The bound is sufficient and must be checked at each step as the state changes. Mass
conservation additionally requires mass-balanced gains; implicit schemes are outside this result.

Source: S. Kumar and D. Ramkrishna, *On the solution of population balance equations by
discretization—I. A fixed pivot technique*, Chemical Engineering Science 51 (1996),
1311–1332, Sections 3.2–3.4. -/
theorem_wanted explicit_euler_step_nonneg {M : ℕ} (n : Fin M → ℝ)
    (K : Fin M → Fin M → ℝ) (b : Fin M → ℝ) (d : Fin M → Fin M → ℝ)
    (hn : ∀ k, 0 ≤ n k) (hK_nonneg : ∀ i j, 0 ≤ K i j) (hb : ∀ i, 0 ≤ b i)
    (hd_nonneg : ∀ i, 0 < b i → ∀ k, 0 ≤ d k i)
    (Δt : ℝ) (hΔt : 0 ≤ Δt)
    (hstep : ∀ k, Δt * aggregationBreakageLoss n K b k ≤ 1) :
    ∀ k, 0 ≤ n k + Δt *
      (aggregationBreakageGain n K b d k - aggregationBreakageLoss n K b k * n k)

end WantedExt.Chemistry.ExplicitEulerPositivityWanted
