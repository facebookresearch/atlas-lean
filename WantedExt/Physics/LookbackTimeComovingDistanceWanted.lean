/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Lookback time and radial comoving distance -/

namespace WantedExt.Physics

open Set

/-- **Lookback time and comoving distance as redshift integrals.** In cosmic-time coordinates
for an FLRW spacetime, let the scale factor `a` be positive and continuously differentiable on
an open interval `I`, with `a t₀ = 1`. Let `tₑ ≤ t₀` lie in `I`, and suppose the expansion rate
`deriv a t / a t` is positive on `[tₑ, t₀]`. The function `H` expresses that same rate in
redshift coordinates: `H (1 / a t - 1) = deriv a t / a t`.

Let `c > 0` be the speed of light, and define the redshift `z t = 1 / a t - 1` and the integrals
`tL u = ∫₀ᵘ dv / ((1 + v) * H v)` and `DC u = c * ∫₀ᵘ dv / H v`. Then `z t₀ = 0`, and for each
`t ∈ [tₑ, t₀]`, setting `u = z t`, one has `0 ≤ u ≤ z tₑ`, `tL u = t₀ - t` (the elapsed cosmic
time) and `DC u = c * ∫ₜᵗ₀ dτ / a τ` (the radial comoving distance, by radial null propagation,
measured on today's spatial slice because `a t₀ = 1`). Both integrals vanish at zero redshift,
and for every `u ∈ [0, z tₑ]` with `u > 0`, one has `c * tL u < DC u`.

The open model interval supplies ordinary derivatives at the endpoints of the observation
segment without imposing higher regularity. No spatial curvature or matter-content assumption
is made. The strict inequality is derived by comparing the integrands for positive redshift.

In Hogg's model, `H(u) = H₀ E(u)` with `E(u)² = Ω_M (1 + u)³ + Ω_k (1 + u)² + Ω_Λ`
(*Distance measures in cosmology*, §4); this statement allows an arbitrary positive expansion
history instead.

Sources: D. W. Hogg, *Distance measures in cosmology*, §4, Eq. (14), and §10, Eq. (29), with
`H(u) = H₀ E(u)`; D. Tong, *Cosmology*, §1.1.2 (the FRW metric) and §1.1.3 (redshift).
https://ned.ipac.caltech.edu/level5/Hogg/Hogg4.html
https://ned.ipac.caltech.edu/level5/Hogg/Hogg10.html
https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmohtml/S1.html#SS1.SSS2
https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmohtml/S1.html#SS1.SSS3 -/
public theorem_wanted lookback_time_comoving_distance (a H : ℝ → ℝ) (I : Set ℝ)
    {tₑ t₀ c : ℝ} (hI : IsOpen I) (hInterval : I.OrdConnected)
    (ha : ContDiffOn ℝ 1 a I) (ha_pos : ∀ t ∈ I, 0 < a t)
    (htₑ : tₑ ∈ I) (ht₀ : t₀ ∈ I) (ht : tₑ ≤ t₀) (ha₀ : a t₀ = 1)
    (hExpansion : ∀ t ∈ Icc tₑ t₀, 0 < deriv a t / a t)
    (hH : ∀ t ∈ Icc tₑ t₀, H (1 / a t - 1) = deriv a t / a t)
    (hc : 0 < c) :
    let z : ℝ → ℝ := fun t => 1 / a t - 1
    let tL : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..u, 1 / ((1 + v) * H v)
    let DC : ℝ → ℝ := fun u => c * ∫ v in (0 : ℝ)..u, 1 / H v
    z t₀ = 0 ∧
    (∀ t ∈ Icc tₑ t₀, z t ∈ Icc 0 (z tₑ) ∧
      t₀ - t = tL (z t) ∧ (c * ∫ τ in t..t₀, 1 / a τ) = DC (z t)) ∧
    tL 0 = 0 ∧ DC 0 = 0 ∧
    ∀ u ∈ Icc 0 (z tₑ), 0 < u → c * tL u < DC u

end WantedExt.Physics
