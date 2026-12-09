/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Kinetics.ExitAgeDistribution
public import PhyslibExt.Chemistry.Kinetics.RateLaws
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators

namespace MathlibExt.Chemistry

/-- **Conversion from a residence-time distribution.** For steady flow at constant density,
with eventual exit and common inlet concentration `c₀ > 0`, let `P` be the outlet-flow-weighted
probability law on nonnegative residence times, as in `exitAgeDistribution_steadyFlow`.
Segregation and common batch kinetics are expressed by `hsegregation`: the outlet concentration
is the flow-weighted mean of the exiting element concentrations `c₀ * (1 - X_b t)`.
With `X_out = 1 - c_out / c₀`, the conversion is `∫ t in Ici 0, X_b t ∂P`.
Almost-everywhere measurability and bounds `0 ≤ X_b ≤ 1` suffice; no density or finite mean
residence time is required, so atoms are allowed.

For constant first-order loss `k ≥ 0`, a batch concentration `c_b` satisfying
`c_b' = -k * c_b`, `c_b 0 = c₀`, and the same exiting element concentrations has
`1 - X_out = ∫ t in Ici 0, Real.exp (-k * t) ∂P`; at `k = 0`, `X_out = 0`.
Here `Chemistry.Kinetics.firstOrderSol` is the integrated law, whose uniqueness is supplied by
`Chemistry.Kinetics.firstOrderSol_unique`.
Linear mixing independence is expressed for a finite convex mixture: evolving concentrations
`a i` to age `s`, mixing with weights `w i`, and evolving to age `t ≥ s` gives the same
concentration as evolving each to age `t` and then mixing. The general conversion formula
assumes segregation; no claim about unspecified nonlinear mixing models is made.

Source: H. S. Fogler, *Elements of Chemical Reaction Engineering*, 5th ed., Chapter 17,
§§17.1.2 and 17.2.1, especially Eq. (17-2) and the first-order case,
https://websites.umich.edu/~elements/5e/17chap/Fogler_Web_Ch17.pdf. -/
theorem_wanted residenceTimeConversion_segregation
    (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP_nonneg : ∀ᵐ t ∂P, 0 ≤ t)
    (c₀ c_out X_out : ℝ) (hc₀ : 0 < c₀)
    (X_b : ℝ → ℝ)
    (hX_measurable : AEMeasurable X_b P)
    (hX_bounds : ∀ᵐ t ∂P, X_b t ∈ Icc (0 : ℝ) 1)
    (hsegregation : c_out = ∫ t in Ici (0 : ℝ), c₀ * (1 - X_b t) ∂P)
    (hconversion : X_out = 1 - c_out / c₀) :
    X_out = (∫ t in Ici (0 : ℝ), X_b t ∂P) ∧
      (∀ (k : ℝ), 0 ≤ k →
        (∀ (c_b : ℝ → ℝ),
          (∀ t : ℝ, 0 ≤ t → HasDerivAt c_b (-k * c_b t) t) →
          c_b 0 = c₀ →
          (∀ᵐ t ∂P, c_b t = c₀ * (1 - X_b t)) →
          (1 - X_out = ∫ t in Ici (0 : ℝ), Real.exp (-k * t) ∂P) ∧
            (k = 0 → X_out = 0)) ∧
        (∀ (n : ℕ) (w a : Fin n → ℝ) (s t : ℝ),
          (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → (∀ i, 0 ≤ a i) →
          0 ≤ s → s ≤ t →
          Chemistry.Kinetics.firstOrderSol
              (∑ i, w i * Chemistry.Kinetics.firstOrderSol (a i) k s) k (t - s) =
            ∑ i, w i * Chemistry.Kinetics.firstOrderSol (a i) k t))

end MathlibExt.Chemistry
