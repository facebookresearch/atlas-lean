/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Rate-to-probability error for a synchronous contagion update

For an event of rate `λ > 0` observed over a nonnegative time window `Δt`, its exact occurrence
probability in isolation is `1 - exp (-(λ * Δt))`. The linear discrete-time approximation
`λ * Δt` overstates this probability by a nonnegative amount at most `(λ * Δt) ^ 2 / 2`.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.RateToProbabilityErrorWanted

/-- For an event of rate `λ > 0` over a time window `Δt ≥ 0`, the error from replacing the exact
probability `1 - exp (-(λ * Δt))` by the linear approximation `λ * Δt` lies between zero and
`(λ * Δt) ^ 2 / 2`.

Source: P. G. Fennell, S. Melnik and J. P. Gleeson, "Limitations of discrete-time approaches to
continuous-time contagion dynamics", *Physical Review E* 94 (2016), 052125, Section II.B,
Eqs. (5)–(6) and Figure 2, https://doi.org/10.1103/PhysRevE.94.052125. The source gives the exact
probability and the error formula; the quadratic upper bound follows from the standard second-order
exponential estimate. -/
theorem_wanted rateToProbabilityError_bounds (rate Δt : ℝ) (hrate : 0 < rate) (hΔt : 0 ≤ Δt) :
    0 ≤ rate * Δt - (1 - Real.exp (-(rate * Δt))) ∧
      rate * Δt - (1 - Real.exp (-(rate * Δt))) ≤ (rate * Δt) ^ 2 / 2

end WantedExt.Biology.Epidemiology.RateToProbabilityErrorWanted
