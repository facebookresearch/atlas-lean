/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The betatron two-to-one condition -/

open Set Filter Topology

namespace WantedExt.Physics

/-- Let `T > 0` and let `B r t` be the axial magnetic field `B_z (r, t)` in the plane `z = 0`,
continuously differentiable on `[0, ∞) × [0, T]`, and `E r t` the azimuthal induced field
`E_φ (r, t)`, continuously differentiable on `(0, ∞) × [0, T]`. They satisfy the `z`-component of
Faraday's law `(1 / r) * ∂ᵣ (r * E r t) = -∂ₜ B r t` for `r > 0` and `t ∈ [0, T]`, and regularity at
the axis, `r * E r t → 0` as `r → 0⁺`. (Time derivatives are within `[0, T]`.) With the mean field
over the disk of radius `r`, `Bav r t = (2 / r ^ 2) * ∫ s in 0..r, s * B s t`:

1. `E r t = -(r / 2) * ∂ₜ Bav r t` for `r > 0` and `t ∈ [0, T]`;
2. fix `r₀ > 0` and a charge `q ≠ 0`, and let `p`, the azimuthal momentum of a particle on
   the circle `r = r₀`, be continuously differentiable on `[0, T]` with `p' t = q * E r₀ t` for all
   `t ∈ [0, T]`. For a nonzero azimuthal velocity `v`, the circle is an orbit of the radial
   Lorentz-force balance at time `t`, namely `-p t * v / r₀ = q * v * B r₀ t` (the momentum turns at
   the rate `-p t * v / r₀`, which the radial force `q * v * B r₀ t` supplies), exactly when
   `p t = -q * r₀ * B r₀ t`, for every `t ∈ [0, T]`; the nonzero velocity is needed, since at rest
   with `p t = 0` and `B r₀ t ≠ 0` the radial equation reads `0 = 0` but the momentum equality
   fails. This momentum equality, the orbit condition, holds for all `t ∈ [0, T]` if and only if it
   holds at `t = 0` and `B r₀ t - B r₀ 0 = (1 / 2) * (Bav r₀ t - Bav r₀ 0)` for all `t ∈ [0, T]`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 17-3, Eqs. (17.4)–(17.12). -/
public theorem_wanted betatron_condition {T : ℝ} (hT : 0 < T) (B E : ℝ → ℝ → ℝ)
    (hB : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => B p.1 p.2) (Ici 0 ×ˢ Icc 0 T))
    (hE : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => E p.1 p.2) (Ioi 0 ×ˢ Icc 0 T))
    (hFaraday : ∀ r : ℝ, 0 < r → ∀ t ∈ Icc 0 T,
      1 / r * deriv (fun s => s * E s t) r = -derivWithin (fun u => B r u) (Icc 0 T) t)
    (hAxis : ∀ t ∈ Icc 0 T, Tendsto (fun r => r * E r t) (𝓝[>] 0) (𝓝 0)) :
    let Bav : ℝ → ℝ → ℝ := fun r t => 2 / r ^ 2 * ∫ s in (0 : ℝ)..r, s * B s t
    (∀ r : ℝ, 0 < r → ∀ t ∈ Icc 0 T,
      E r t = -(r / 2) * derivWithin (fun u => Bav r u) (Icc 0 T) t) ∧
    ∀ (r₀ q : ℝ) (p : ℝ → ℝ), 0 < r₀ → q ≠ 0 → ContDiffOn ℝ 1 p (Icc 0 T) →
      (∀ t ∈ Icc 0 T, derivWithin p (Icc 0 T) t = q * E r₀ t) →
      (∀ t ∈ Icc 0 T, ∀ v : ℝ, v ≠ 0 →
        (-p t * v / r₀ = q * v * B r₀ t ↔ p t = -q * r₀ * B r₀ t)) ∧
      ((∀ t ∈ Icc 0 T, p t = -q * r₀ * B r₀ t) ↔
        (p 0 = -q * r₀ * B r₀ 0 ∧
          ∀ t ∈ Icc 0 T, B r₀ t - B r₀ 0 = 1 / 2 * (Bav r₀ t - Bav r₀ 0)))

end WantedExt.Physics
