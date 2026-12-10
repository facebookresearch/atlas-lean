/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Physlib.Cosmology.FLRW.Distances
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # The luminosity distance to second order in redshift -/

open Asymptotics Filter Set Topology

namespace WantedExt.Physics

open Cosmology Cosmology.FLRW Cosmology.FLRW.FriedmannEquation Time

/-- Let `U` be a Friedmann–Lemaître–Robertson–Walker model (`Cosmology.FLRW`): a scale factor
`a = U.a`, positive on an open interval `U.I` of cosmic time, with spatial geometry `U.geometry`
of curvature constant `K = U.geometry.curvature`, so that the metric is
`-c² dt² + a(t)² (dχ² + S_K(χ)² dΩ²)` with transverse comoving distance
`S_K = U.transverseComovingDistance`, equal to `sin (√K * χ) / √K`, `χ` or
`sinh (√(-K) * χ) / √(-K)` according as `K > 0`, `K = 0` or `K < 0`; every `K : ℝ` is the curvature
of some spatial geometry. Let `c` be the (positive) speed of light, let `t₀ ∈ U.I`, let `a` be of
class `C³` on `U.I`, and let the Hubble constant `H₀ = ∂ₜ a t₀ / a t₀` be positive. Put
`q₀ = -(∂ₜ (∂ₜ a) t₀ * a t₀) / (∂ₜ a t₀) ^ 2` (the deceleration parameter) and
`j₀ = ∂ₜ (∂ₜ (∂ₜ a)) t₀ * a t₀ ^ 2 / (∂ₜ a t₀) ^ 3` (the jerk parameter). For an emission time
`tₑ`, the comoving distance of a radial light ray is `χ tₑ = c * ∫ t in tₑ..t₀, 1 / a t`
(`U.comovingDistance c tₑ t₀`), its redshift `z tₑ` satisfies `1 + z tₑ = a t₀ / a tₑ`
(`U.redshift t₀ tₑ`), and the luminosity distance is `d_L tₑ = (1 + z tₑ) * a t₀ * S_K (χ tₑ)`.
Then

* `z tₑ → 0⁺` as `tₑ → t₀⁻`;
* `z` is strictly decreasing on some interval `(t₁, t₀]` with `t₁ < t₀`;
* `d_L = (c / H₀) * (z + (1 - q₀) / 2 * z ^ 2) + O(z ^ 3)` as `tₑ → t₀⁻`;
* refining this, as `tₑ → t₀⁻`,
  `d_L = (c / H₀) * (z + (1 - q₀) / 2 * z ^ 2
    - (1 - q₀ - 3 * q₀ ^ 2 + j₀ + K * c ^ 2 / (H₀ ^ 2 * a t₀ ^ 2)) / 6 * z ^ 3) + o(z ^ 3)`.

So spatial curvature first enters at order `z ^ 3`, whose coefficient depends on `j₀` and on
`K * c ^ 2 / (H₀ ^ 2 * a t₀ ^ 2)`. Since `z` is continuous and strictly decreasing on `(t₁, t₀]`
with `z t₀ = 0`, it maps a left neighbourhood of `t₀` homeomorphically onto a right neighbourhood
of `0`, so the relations along `tₑ → t₀⁻` are the same relations in terms of `z` as `z → 0⁺`. The
explicit `z ^ 3` coefficient is the source's third-order term; `C³` regularity of `a` makes it
valid with an `o(z ^ 3)` remainder.

Source: M. Visser, *Jerk, snap and the cosmological equation of state*, Classical and Quantum
Gravity 21 (2004), 2603–2616, [arXiv:gr-qc/0309109v4](https://arxiv.org/abs/gr-qc/0309109v4),
Section 4, Eqs. (31)–(46). -/
public theorem_wanted luminosity_distance_second_order (U : FLRW) (c : SpeedOfLight) {t₀ : Time}
    (ht₀ : t₀ ∈ U.I) (ha : ContDiffOn ℝ 3 U.a U.I) (hH₀ : 0 < hubbleConstant U.a t₀) :
    let H₀ : ℝ := hubbleConstant U.a t₀
    let q₀ : ℝ := decelerationParameter U.a t₀
    let j₀ : ℝ := ∂ₜ (∂ₜ (∂ₜ U.a)) t₀ * U.a t₀ ^ 2 / (∂ₜ U.a t₀) ^ 3
    let K : ℝ := U.geometry.curvature
    let z : Time → ℝ := U.redshift t₀
    let dL : Time → ℝ := fun tₑ =>
      (1 + z tₑ) * U.a t₀ * U.transverseComovingDistance (U.comovingDistance c tₑ t₀)
    Tendsto z (𝓝[<] t₀) (𝓝[>] 0) ∧
      (∃ t₁ < t₀, StrictAntiOn z (Ioc t₁ t₀)) ∧
      (fun tₑ => dL tₑ - (c : ℝ) / H₀ * (z tₑ + (1 - q₀) / 2 * z tₑ ^ 2)) =O[𝓝[<] t₀]
        (fun tₑ => z tₑ ^ 3) ∧
      (fun tₑ => dL tₑ - (c : ℝ) / H₀ * (z tₑ + (1 - q₀) / 2 * z tₑ ^ 2 -
          (1 - q₀ - 3 * q₀ ^ 2 + j₀ + K * (c : ℝ) ^ 2 / (H₀ ^ 2 * U.a t₀ ^ 2)) / 6 * z tₑ ^ 3))
        =o[𝓝[<] t₀] (fun tₑ => z tₑ ^ 3)

end WantedExt.Physics
