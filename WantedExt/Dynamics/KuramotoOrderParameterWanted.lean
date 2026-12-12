/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Dynamics.FiniteKuramotoModelShared

/-! # Kuramoto complex order parameter and mean-field form -/

@[expose] public section

open WantedExt.Dynamics.FiniteKuramotoModel

namespace WantedExt.Dynamics.KuramotoOrderParameter

/-- **Kuramoto complex order parameter.** For phases `θ : Fin N → ℝ`, the complex number
`Z(θ) = (1 / N) * ∑ j, exp (i θ j)`, the centroid of the phases placed on the unit circle. -/
noncomputable def orderParameter (N : ℕ) (θ : Fin N → ℝ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ j, Complex.exp ((θ j : ℂ) * Complex.I)

/-- **Kuramoto complex order parameter and mean-field form.** Let `N ≥ 2`, `ω : Fin N → ℝ`,
`K ≥ 0`, and let `θ : ℝ → Fin N → ℝ` solve the finite-`N` Kuramoto model,
`θ̇(t) = kuramotoField N ω K (θ t)` for every real `t`. Write `Z(t) = orderParameter N (θ t)`
and `r(t) = ‖Z(t)‖`, and let `ω̄ = (1 / N) * ∑ i, ω i` be the mean frequency. Then:

* `0 ≤ r(t) ≤ 1` for every `t`;
* (exact mean-field coupling) for every `t`, every real `ψ` with `Z(t) = r(t) * exp (i ψ)` (any
  `ψ` when `r(t) = 0`) and every oscillator `i`,
  `(1 / N) * ∑ j, sin (θ j - θ i) = Im (Z(t) * exp (-i θ i)) = r(t) * sin (ψ - θ i)` at time
  `t`, and `θ i` has derivative `ω i + K * r(t) * sin (ψ - θ i (t))` at `t`;
* (mean-phase conservation) the average phase `θ̄(t) = (1 / N) * ∑ i, θ i (t)` has derivative
  `ω̄` at every `t`, and `θ̄(t) = θ̄(0) + ω̄ * t`;
* (rotational symmetry) the co-rotating phases `θ̃ i (t) = θ i (t) - ω̄ * t` solve the
  Kuramoto model with the shifted frequencies `ω̃ i = ω i - ω̄`, whose sum is zero.

References (the page's sources): S. H. Strogatz, "From Kuramoto to Crawford: exploring the onset
of synchronization in populations of coupled oscillators", Physica D 143 (2000), no. 1–4, 1–20,
Section 2, Equations (2.2)–(2.4), https://doi.org/10.1016/S0167-2789(00)00094-4; J. A. Acebrón,
L. L. Bonilla, C. J. Pérez Vicente, F. Ritort and R. Spigler, "The Kuramoto model: A simple
paradigm for synchronization phenomena", Reviews of Modern Physics 77 (2005), no. 1, 137–185,
Section II.A, https://doi.org/10.1103/RevModPhys.77.137. -/
public theorem_wanted kuramoto_orderParameter_meanField (N : ℕ) (hN : 2 ≤ N)
    (omega : Fin N → ℝ) (K : ℝ) (hK : 0 ≤ K) (θ : ℝ → Fin N → ℝ)
    (hθ : ∀ t, HasDerivAt θ (kuramotoField N omega K (θ t)) t) :
    let ωbar : ℝ := (N : ℝ)⁻¹ * ∑ i, omega i
    (∀ t, 0 ≤ ‖orderParameter N (θ t)‖ ∧ ‖orderParameter N (θ t)‖ ≤ 1) ∧
    (∀ (t ψ : ℝ), orderParameter N (θ t) =
        (‖orderParameter N (θ t)‖ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) →
      ∀ i, (N : ℝ)⁻¹ * ∑ j, Real.sin (θ t j - θ t i) =
          (orderParameter N (θ t) * Complex.exp (-((θ t i : ℂ) * Complex.I))).im ∧
        (orderParameter N (θ t) * Complex.exp (-((θ t i : ℂ) * Complex.I))).im =
          ‖orderParameter N (θ t)‖ * Real.sin (ψ - θ t i) ∧
        HasDerivAt (fun s => θ s i)
          (omega i + K * ‖orderParameter N (θ t)‖ * Real.sin (ψ - θ t i)) t) ∧
    (∀ t, HasDerivAt (fun s => (N : ℝ)⁻¹ * ∑ i, θ s i) ωbar t) ∧
    (∀ t, (N : ℝ)⁻¹ * ∑ i, θ t i = (N : ℝ)⁻¹ * ∑ i, θ 0 i + ωbar * t) ∧
    (∀ t, HasDerivAt (fun s i => θ s i - ωbar * s)
      (kuramotoField N (fun i => omega i - ωbar) K (fun i => θ t i - ωbar * t)) t) ∧
    ∑ i, (omega i - ωbar) = 0

end WantedExt.Dynamics.KuramotoOrderParameter
