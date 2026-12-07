/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Martingale.Basic
public import MathlibExt.Probability.MarkovChainFunctionCK

/-!
# The discrete Dynkin martingale

Subtracting the accumulated one-step drift from a bounded observable of a Markov
chain gives a martingale. This finite-sum normalization starts at zero.
-/

public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.MarkovChainChapmanKolmogorov

namespace MathlibExt.Probability.MarkovChainDynkin

variable {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → S} {ℱ : Filtration ℕ m} {κ : Kernel S S} [IsMarkovKernel κ]

namespace IsMarkovChain

/-- **Discrete Dynkin martingale for a bounded observable.** Let `X` be a Markov chain
with kernel `κ` relative to `ℱ`, and let `f` be a bounded measurable real observable.
Write `Kf(x) = ∫ y, f y ∂(κ x)`. Then the process
`Mₙ = f(Xₙ) - f(X₀) - ∑ k < n, (Kf(Xₖ) - f(Xₖ))` is a martingale for `ℱ`.

The process is adapted, and each `Mₙ` is integrable by measurability, boundedness
of `f` and `Kf`, and finiteness of the sum. Its increment `f(Xₙ₊₁) - Kf(Xₙ)` has conditional
mean zero by the one-step function form of Chapman–Kolmogorov. Apply the
martingale criterion for zero conditional increments.

Source: R. Durrett, *Probability: Theory and Examples*, fifth edition, 2019,
§5.2, Theorem 5.2.3 (the one-step conditional expectation); the compensation
calculation is given above. -/
theorem_wanted martingale_dynkin (hX : IsMarkovChain X ℱ κ μ) {f : S → ℝ}
    (hf : StronglyMeasurable f) (hfb : ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C) :
    Martingale (fun n ω ↦ f (X n ω) - f (X 0 ω) -
      ∑ k ∈ Finset.range n, ((∫ y, f y ∂(κ (X k ω))) - f (X k ω))) ℱ μ

end IsMarkovChain

end MathlibExt.Probability.MarkovChainDynkin
