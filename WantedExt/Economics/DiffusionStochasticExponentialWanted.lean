/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Finance.DiffusionStochasticExponential
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LocalProperty

/-!
# The stochastic exponential of a diffusion is a nonnegative continuous local martingale

The definitions are in `Domains.Economics.Finance.DiffusionStochasticExponential`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Domains.Economics.Finance.DiffusionStochasticExponential

/-- **The stochastic exponential of a diffusion is a nonnegative continuous local martingale.**
Let `μ, σ` satisfy the Engelbert–Schmidt conditions on `J = (l, r)`, let `b` be a Borel function
with `b²/σ² ∈ L¹_loc(J)`, let `x₀ ∈ J`, and let `Y` be a solution of `dY = μ(Y) dt + σ(Y) dW`,
`Y_0 = x₀`, that possibly exits `J`, on a filtered probability space with Brownian motion `W`.
If `Z` is the stochastic exponential of `∫ b(Y) dW` (with `Z = 0` after the exit time `ζ` when
`∫_0^ζ b²(Y) du = ∞`), then almost surely `Z ≥ 0` and `Z` has continuous paths, and `Z` is a local
martingale: it is a martingale along some localizing sequence of stopping times, in the sense of
Mathlib's `ProbabilityTheory.Locally`.

The source notes that continuity at `ζ` on `{ζ < ∞, ∫_0^ζ b²(Y) du = ∞}` follows from the
Dambis–Dubins–Schwarz theorem.

Source: [A. Mijatović and M. Urusov, *On the martingale property of certain local martingales*
(§2, the paragraph after (9))][mijatovic2010martingale]. -/
public theorem_wanted isStochasticExponential_nonneg_continuous_locally_martingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) {l r : EReal} {μ σ b : ℝ → ℝ} {x₀ : ℝ}
    {Y : ℝ≥0 → Ω → EReal} {Z : ℝ≥0 → Ω → ℝ} (hES : IsEngelbertSchmidt l r μ σ)
    (hb : Measurable b) (hb8 : LocIntOnState l r (fun x => b x ^ 2 / σ x ^ 2))
    (hx₀ : x₀ ∈ stateSpace l r) (hY : IsDiffusionSolution P F W l r μ σ x₀ Y)
    (hZ : IsStochasticExponential P F W l r b Y Z) :
    (∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω) ∧ (∀ᵐ ω ∂P, Continuous fun t => Z t ω) ∧
      Locally (fun X => Martingale X F P) F Z P

end Domains.Economics.Finance.DiffusionStochasticExponential
