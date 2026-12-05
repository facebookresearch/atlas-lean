/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.PoissonProcess

/-!
# Poisson arrivals during an independent service time
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- The count of arrivals during an independent service time has a mixed Poisson law.
For a jointly measurable Poisson process with almost surely right-continuous paths, the
mixing rate is the arrival rate times the service time. The probability generating function
is the service-time Laplace transform at `r * (1 - z)` for `‖z‖ ≤ 1`, and the mean count
is the arrival rate times the mean service time, with means in `ℝ≥0∞`.

Independence is with the process as a random path. See Adan and Resing, *Queueing Systems*
(2015), §7.2, equation (7.2) and the generating function used in the derivation of (7.5). -/
theorem_wanted poissonArrivalsDuringIndependentService
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonProcess N r P)
    (hNmeas : Measurable (Function.uncurry N))
    (hNright : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s ↦ N s ω) (Set.Ici t) t)
    {B : Ω → ℝ≥0} (hB : Measurable B) (hIndep : IndepFun B (fun ω t ↦ N t ω) P) :
    (∀ n : ℕ, P.real {ω | N (B ω) ω = n} =
      ∫ ω, Real.exp (-((r : ℝ) * (B ω : ℝ))) * ((r : ℝ) * (B ω : ℝ)) ^ n /
        (n.factorial : ℝ) ∂P) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → (∫ ω, z ^ (N (B ω) ω) ∂P) =
      ∫ ω, Complex.exp (((r : ℝ) : ℂ) * ((B ω : ℝ) : ℂ) * (z - 1)) ∂P) ∧
    (∫⁻ ω, (N (B ω) ω : ℝ≥0∞) ∂P) =
      (r : ℝ≥0∞) * ∫⁻ ω, (B ω : ℝ≥0∞) ∂P

end ProbabilityTheory
