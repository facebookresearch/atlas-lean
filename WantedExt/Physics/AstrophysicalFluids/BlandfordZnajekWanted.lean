/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.KerrMetricWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Blandford–Znajek electromagnetic energy extraction

Points of the Boyer–Lindquist chart are `x = (t, r, θ, φ) : Fin 4 → ℝ`; electromagnetic fields
are antisymmetric matrices of covariant components `F x i j`.
-/

open Filter Topology Asymptotics Matrix

namespace WantedExt.Physics.AstrophysicalFluids

open Real WantedExt.Physics

@[expose] public section

/-- The stationary, axisymmetric, degenerate field on Kerr determined by a poloidal flux
`ψ(r, θ)`, field-line angular velocity `Ω_F(ψ)` and poloidal current `I(ψ)`, in Boyer–Lindquist
components: `F = dψ ∧ (dφ - Ω_F dt) - (I Σ / (2π Δ sin θ)) dr ∧ dθ`, with `Σ = kerrSigma` and
`Δ = kerrDelta` (the sign of the current term fixes the orientation convention for `I`). -/
noncomputable def fluidBZField (M a : ℝ) (ψ : ℝ → ℝ → ℝ) (ΩF I : ℝ → ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let θ := x 2
  let ψr := deriv (fun s => ψ s θ) r
  let ψθ := deriv (fun s => ψ r s) θ
  let w := ΩF (ψ r θ)
  let β := I (ψ r θ) * kerrSigma a r θ / (2 * π * kerrDelta M a r * sin θ)
  !![0, w * ψr, w * ψθ, 0;
     -(w * ψr), 0, -β, ψr;
     -(w * ψθ), β, 0, ψθ;
     0, -ψr, -ψθ, 0]

/-- The inverse Jacobian `∂x/∂y` from ingoing Kerr coordinates `y = (v, r, θ, φ̃)` to
Boyer–Lindquist coordinates at radius `r`, from `dt = dv - (r² + a²)/Δ dr` and
`dφ = dφ̃ - a/Δ dr`; covariant components transform as `F_in = Jᵀ F_BL J`. -/
noncomputable def fluidBZIngoingJac (M a r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -((r ^ 2 + a ^ 2) / kerrDelta M a r), 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, -(a / kerrDelta M a r), 0, 1]

end

/-- **Blandford–Znajek energy extraction.** Let `0 < a < M`, `r₊ = M + √(M² - a²)` and
`Ω_H = a/(r₊² + a²)`. Let `ψ` be `C²` and `Ω_F`, `I` be `C¹`, and let `F = fluidBZField`.

* Znajek horizon condition: for `θ ∈ (0, π)`, all ingoing-coordinate components of `F` stay
  bounded as `r → r₊⁺` iff at `r = r₊`
  `I = 2π (Ω_H - Ω_F) (r₊² + a²) sin θ / (r₊² + a² cos² θ) ∂_θψ` (so `k = 2π` here).
* Energy flux: on the chart outside the horizon, the outward energy flux density
  `-√(-g) T^r_t = -Σ sin θ F^{rα} F_{tα}` (with `F^{rα} = g^{rγ} g^{αβ} F_{γβ}`) equals
  `Ω_F I ∂_θψ / (2π)`, a positive multiple of `Ω_F I` per unit poloidal flux `dψ`.
* Under the Znajek condition, at the horizon this density equals
  `Ω_F (Ω_H - Ω_F) (r₊² + a²) sin θ (∂_θψ)² / Σ₊`; where `∂_θψ ≠ 0` it is positive iff
  `0 < Ω_F < Ω_H`, and `w ↦ w (Ω_H - w)` is maximized exactly at `w = Ω_H / 2`.

The perturbative split-monopole solution with `Ω_F = Ω_H/2` is not stated here.

Source: R. D. Blandford and R. L. Znajek, "Electromagnetic extraction of energy from Kerr black
holes", Monthly Notices of the Royal Astronomical Society 179 (1977), 433–456,
doi:10.1093/mnras/179.3.433. -/
public theorem_wanted blandford_znajek_energy_extraction (M a : ℝ) (ha : 0 < a) (haM : a < M)
    (ψ : ℝ → ℝ → ℝ) (ΩF I : ℝ → ℝ)
    (hψ : ContDiff ℝ 2 (fun z : ℝ × ℝ => ψ z.1 z.2)) (hΩF : ContDiff ℝ 1 ΩF)
    (hI : ContDiff ℝ 1 I) :
    let rp : ℝ := M + Real.sqrt (M ^ 2 - a ^ 2)
    let ΩH : ℝ := a / (rp ^ 2 + a ^ 2)
    let F := fluidBZField M a ψ ΩF I
    let Fing : ℝ → ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun r θ =>
      (fluidBZIngoingJac M a r)ᵀ * F ![0, r, θ, 0] * fluidBZIngoingJac M a r
    let ψθ : ℝ → ℝ → ℝ := fun r θ => deriv (fun s => ψ r s) θ
    let Znajek : ℝ → Prop := fun θ =>
      I (ψ rp θ) = 2 * π * (ΩH - ΩF (ψ rp θ)) * (rp ^ 2 + a ^ 2) * sin θ /
        (rp ^ 2 + a ^ 2 * cos θ ^ 2) * ψθ rp θ
    let flux : (Fin 4 → ℝ) → ℝ := fun x =>
      -(kerrSigma a (x 1) (x 2) * sin (x 2)) *
        ∑ γ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          (kerrMetric M a x)⁻¹ 1 γ * (kerrMetric M a x)⁻¹ α β * F x γ β * F x 0 α
    -- the Znajek horizon condition
    (∀ θ ∈ Set.Ioo 0 π,
      (∀ i j : Fin 4, (fun r => Fing r θ i j) =O[𝓝[>] rp] (fun _ => (1 : ℝ))) ↔ Znajek θ) ∧
    -- the energy flux density
    (∀ x ∈ kerrChart M a, rp < x 1 →
      flux x = ΩF (ψ (x 1) (x 2)) * I (ψ (x 1) (x 2)) * ψθ (x 1) (x 2) / (2 * π)) ∧
    -- extraction condition and optimal field-line angular velocity
    (∀ θ ∈ Set.Ioo 0 π, Znajek θ →
      ΩF (ψ rp θ) * I (ψ rp θ) * ψθ rp θ / (2 * π) =
          ΩF (ψ rp θ) * (ΩH - ΩF (ψ rp θ)) * (rp ^ 2 + a ^ 2) * sin θ * ψθ rp θ ^ 2 /
            kerrSigma a rp θ ∧
        (ψθ rp θ ≠ 0 →
          (0 < ΩF (ψ rp θ) * I (ψ rp θ) * ψθ rp θ / (2 * π) ↔
            0 < ΩF (ψ rp θ) ∧ ΩF (ψ rp θ) < ΩH))) ∧
    (∀ w : ℝ, w * (ΩH - w) ≤ ΩH / 2 * (ΩH - ΩH / 2) ∧
      (w * (ΩH - w) = ΩH / 2 * (ΩH - ΩH / 2) ↔ w = ΩH / 2))

end WantedExt.Physics.AstrophysicalFluids
