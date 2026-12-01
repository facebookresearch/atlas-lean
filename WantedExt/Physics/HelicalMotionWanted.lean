/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.CrossProduct

/-! # Helical motion of a charge in a uniform magnetic field -/

open Matrix

namespace WantedExt.Physics

open Real

/-- Let `q ≠ 0`, `m > 0`, `c > 0` and a constant magnetic field `B ≠ 0` in `ℝ³`, written
`Fin 3 → ℝ`,
with `|w| = √(w ⬝ᵥ w)` and `b = |B|⁻¹ • B`. Let `x : ℝ → ℝ³` be `C²` with velocity `v = deriv x` and
`|v t| < c` for all `t`, and let it solve the relativistic Lorentz equation without electric field,
`d/dt (γ t * m • v t) = q • (v t × B)`, with `γ t = (1 - |v t| ^ 2 / c ^ 2) ^ (-1 / 2)`.
Then `|v|`, `γ` and `v ⬝ᵥ b` are constant. With `Ω = -(q / (γ 0 * m)) • B` and the perpendicular
velocity `v⊥ t = v t - (v t ⬝ᵥ b) • b`, one has `deriv v⊥ t = Ω × v⊥ t`: `v⊥` rotates about `b`
with angular velocity vector `Ω`, which for `q > 0` points against `B` (a positive charge circles
clockwise as seen looking against `B`). If `v⊥ 0 ≠ 0`, the trajectory is a circular helix: there is
`x_c` such that, with `r t = x t - x_c - ((v 0 ⬝ᵥ b) * t) • b`, one has `r t ⬝ᵥ b = 0`,
`deriv r t = Ω × r t` and `|r t| = R`, where `R = |p⊥| / (|q| * |B|)` and `p⊥ = γ 0 * m • v⊥ 0`, and
the angular frequency `|Ω|` is `|q| * |B| / (γ 0 * m)`. If `v⊥ 0 = 0`, the motion is uniform along
`b`: `x t = x 0 + (v 0 ⬝ᵥ b * t) • b`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 29-1, Eq. (29.1), and Section 29-2. -/
public theorem_wanted helical_motion {q m c : ℝ} (hq : q ≠ 0) (hm : 0 < m) (hc : 0 < c)
    (B : Fin 3 → ℝ) (hB : B ≠ 0) (x : ℝ → Fin 3 → ℝ) (hx : ContDiff ℝ 2 x)
    (hv : ∀ t, deriv x t ⬝ᵥ deriv x t < c ^ 2)
    (hLorentz : ∀ t, deriv (fun s => ((1 - deriv x s ⬝ᵥ deriv x s / c ^ 2) ^ (-1 / 2 : ℝ) * m) •
        deriv x s) t = q • (deriv x t ⨯₃ B)) :
    let nrm : (Fin 3 → ℝ) → ℝ := fun w => √(w ⬝ᵥ w)
    let b : Fin 3 → ℝ := (nrm B)⁻¹ • B
    let v : ℝ → Fin 3 → ℝ := deriv x
    let γ : ℝ → ℝ := fun t => (1 - v t ⬝ᵥ v t / c ^ 2) ^ (-1 / 2 : ℝ)
    let Ω : Fin 3 → ℝ := -(q / (γ 0 * m)) • B
    let vp : ℝ → Fin 3 → ℝ := fun t => v t - (v t ⬝ᵥ b) • b
    (∀ t, nrm (v t) = nrm (v 0) ∧ γ t = γ 0 ∧ v t ⬝ᵥ b = v 0 ⬝ᵥ b) ∧
    (∀ t, deriv vp t = Ω ⨯₃ vp t) ∧ (0 < q → Ω ⬝ᵥ B < 0) ∧ (q < 0 → 0 < Ω ⬝ᵥ B) ∧
    (vp 0 ≠ 0 → ∃ xc : Fin 3 → ℝ, ∀ t,
      let r : ℝ → Fin 3 → ℝ := fun s => x s - xc - ((v 0 ⬝ᵥ b) * s) • b
      r t ⬝ᵥ b = 0 ∧ deriv r t = Ω ⨯₃ r t ∧
        nrm (r t) = nrm ((γ 0 * m) • vp 0) / (|q| * nrm B) ∧
        nrm Ω = |q| * nrm B / (γ 0 * m)) ∧
    (vp 0 = 0 → ∀ t, x t = x 0 + ((v 0 ⬝ᵥ b) * t) • b)

end WantedExt.Physics
