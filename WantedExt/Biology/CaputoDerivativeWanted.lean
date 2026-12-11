/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace WantedExt.Biology.CaputoDerivativeWanted

open MeasureTheory

/-- The Caputo derivative of positive order `θ`, with `n = ⌈θ⌉`, is the function
on positive times defined, when `n - 1 < θ < n`, by
`D(t) = Γ(n - θ)⁻¹ ∫₀ᵗ (t - τ)^(n - θ - 1) φ⁽ⁿ⁾(τ) dτ`.
At integer order `θ = n`, it is `φ⁽ⁿ⁾(t)`. For `0 < θ < 1`, the same definition
reads `D(t) = Γ(1 - θ)⁻¹ ∫₀ᵗ (t - τ)^(-θ) φ′(τ) dτ`, and at order one
it is `φ′(t)`.

The input `φ : ℝ → ℝ` represents its restriction to `[0, ∞)`, and derivatives
are taken within that half-line. Ordinary derivatives through order `n` must
exist at positive times, and the `n`-th derivative is locally Lebesgue
integrable on `[0, ∞)`. For a finite value at every positive time in the
noninteger case, the weighted integrand is additionally required to be
Lebesgue integrable on `[0, t]`; local integrability of the unweighted
`n`-th derivative alone does not imply this condition. No value at time zero
is specified.

Sources: K. Diethelm, The Analysis of Fractional Differential Equations
(2010), Chapter 3, https://doi.org/10.1007/978-3-642-14574-2;
P. A. Naik et al., European Physical Journal Plus 135 (2020), 795,
Section 2, Definitions 2–4 and 7, https://doi.org/10.1140/epjp/s13360-020-00819-5;
P. Pandey et al., Results in Physics 26 (2021), 104286,
section “Caputo fractional derivatives”, https://doi.org/10.1016/j.rinp.2021.104286. -/
public def_wanted caputo_derivative (θ : ℝ) (hθ : 0 < θ) (φ : ℝ → ℝ)
    (hderiv : ∀ k : ℕ, k < Nat.ceil θ →
      DifferentiableOn ℝ (iteratedDerivWithin k φ (Set.Ici 0)) (Set.Ioi 0))
    (hlocal : LocallyIntegrableOn
      (iteratedDerivWithin (Nat.ceil θ) φ (Set.Ici 0)) (Set.Ici 0))
    (hweighted : ∀ t : ℝ, 0 < t →
      (Nat.ceil θ : ℝ) - 1 < θ → θ < (Nat.ceil θ : ℝ) →
      IntervalIntegrable (fun τ : ℝ =>
        (t - τ) ^ ((Nat.ceil θ : ℝ) - θ - 1) *
          iteratedDerivWithin (Nat.ceil θ) φ (Set.Ici 0) τ) volume 0 t) :
    {D : Set.Ioi (0 : ℝ) → ℝ //
      (∀ t : Set.Ioi (0 : ℝ),
        (Nat.ceil θ : ℝ) - 1 < θ → θ < (Nat.ceil θ : ℝ) →
        D t = (Real.Gamma ((Nat.ceil θ : ℝ) - θ))⁻¹ *
          ∫ τ in (0 : ℝ)..(t : ℝ),
            ((t : ℝ) - τ) ^ ((Nat.ceil θ : ℝ) - θ - 1) *
              iteratedDerivWithin (Nat.ceil θ) φ (Set.Ici 0) τ) ∧
      (∀ t : Set.Ioi (0 : ℝ), θ = (Nat.ceil θ : ℝ) →
        D t = iteratedDerivWithin (Nat.ceil θ) φ (Set.Ici 0) (t : ℝ))}

end WantedExt.Biology.CaputoDerivativeWanted
