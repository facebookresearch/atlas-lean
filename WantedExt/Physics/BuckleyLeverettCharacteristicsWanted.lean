/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Physics.FluidMechanics.ImmiscibleDisplacement
public import Mathlib.Analysis.Calculus.ContDiff.Defs

open Set

namespace WantedExt.Physics

/-- **Buckley–Leverett characteristics before shocks.** Let `S t x` be a jointly `C¹`
saturation field on an open shock-free space-time domain `Ω`, with values in an open saturation
domain `J` on which the fractional flow `f` is `C¹`. For constant porosity `φ > 0` and constant
total flux `q` (possibly zero), assume `φ S_t + (q f(S))_x = 0`, the saturation equation supplied
by `Engineering.Resource.ImmiscibleDisplacement.immiscible_displacement_and_fractional_flow`.
Let `x` be a `C¹` curve on an open connected time interval `T`, remaining in `Ω` and satisfying
`x'(t) = q f'(S(t, x(t))) / φ`.

Then `S(t, x(t))` has derivative zero and equals its value at any reference time `t₀ ∈ T`.
The curve is the straight line
`x(t) = x(t₀) + (t - t₀) * q * f'(S(t₀, x(t₀))) / φ`, the frontal advance equation.
Connectedness of the time interval is explicit so that constancy holds along the whole curve.
Shocks, entropy solutions and the Welge construction are outside this statement.

Source: PERM Inc., *Fundamentals of Fluid Flow in Porous Media*, Chapter 4,
“Buckley-Leverett Theory”, fractional flow, model assumptions and the frontal advance equation.
<https://perminc.com/resources/fundamentals-of-fluid-flow-in-porous-media/chapter-4-immiscible-displacement/buckley-leverett-theory/> -/
public theorem_wanted buckley_leverett_characteristics_before_shocks
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {J T : Set ℝ} (hJ : IsOpen J)
    (hT : IsOpen T) (hTconnected : IsPreconnected T) {t₀ φ q : ℝ}
    (ht₀ : t₀ ∈ T) (hφ : 0 < φ) (S : ℝ → ℝ → ℝ) (f x : ℝ → ℝ)
    (hS : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => S p.1 p.2) Ω)
    (hSrange : ∀ p ∈ Ω, S p.1 p.2 ∈ J) (hf : ContDiffOn ℝ 1 f J)
    (hPDE : ∀ p ∈ Ω,
      φ * deriv (fun τ => S τ p.2) p.1 + deriv (fun y => q * f (S p.1 y)) p.2 = 0)
    (hx : ContDiffOn ℝ 1 x T) (hcurve : ∀ t ∈ T, (t, x t) ∈ Ω)
    (hcharacteristic : ∀ t ∈ T, deriv x t = q * deriv f (S t (x t)) / φ) :
    ∀ t ∈ T, HasDerivAt (fun τ => S τ (x τ)) 0 t ∧
      S t (x t) = S t₀ (x t₀) ∧
      x t = x t₀ + (t - t₀) * q * deriv f (S t₀ (x t₀)) / φ

end WantedExt.Physics
