/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Bulk and shear moduli from Young's modulus and Poisson's ratio -/

open Filter Topology Matrix

namespace WantedExt.Physics

/-- For an isotropic linear elastic solid with Young's modulus `Y > 0` and Poisson's ratio
`-1 < σ < 1/2`, let `strain` send a (symmetric, tension-positive) stress matrix to its strain
matrix, with the principal axes of strain equal to those of stress: for every orthogonal `Q`
(`Qᵀ * Q = 1`) and principal stresses `s`, the stress `Q * diagonal s * Qᵀ` has strain
`Q * diagonal ε * Qᵀ`, where `ε i = (s i - σ * (s j + s k)) / Y` for the two other indices `j`, `k`
(written `∑ j, s j - s i` for their sum). The matrices are `3 × 3` over `ℝ`, indexed by `Fin 3`
in the order `x, y, z`. Let `K = Y / (3 * (1 - 2 * σ))` and `μ = Y / (2 * (1 + σ))`. Then:

1. `K > 0` and `μ > 0`, and every hydrostatic stress `-P • 1`, `P : ℝ`, has volume strain
   `trace (strain (-P • 1)) = -P / K`.
2. Every pure shear stress `g`, with `S 0 1 = S 1 0 = g` and all other components zero, has shear
   angle `θ = 2 * strain S 0 1` with `g = μ * θ`.
3. For principal stresses `s₁ s₂ s₃` whose principal strains satisfy `ε₂ = ε₃ = 0` (uniaxial
   strain), `s₂ = s₃ = σ / (1 - σ) * s₁` and
   `s₁ = (1 - σ) * Y / ((1 + σ) * (1 - 2 * σ)) * ε₁`.
4. Conversely `Y = 9 * K * μ / (3 * K + μ)` and `σ = (3 * K - 2 * μ) / (2 * (3 * K + μ))`, and every
   pair of positive reals `K, μ` is the pair of moduli of exactly one `(Y, σ)` with `Y > 0` and
   `-1 < σ < 1/2`.
5. At the ends of the range the law degenerates: for fixed `Y > 0`, `K` tends to infinity as
   `σ → 1/2` from below, and `μ` tends to infinity as `σ → -1` from above.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Sections 38-1 and 38-2, Eqs. (38.6)–(38.20), and
Section 39-2. -/
public theorem_wanted isotropic_elastic_moduli {Y σ : ℝ} (hY : 0 < Y) (hσ₁ : -1 < σ)
    (hσ₂ : σ < 1 / 2) (strain : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hHooke : ∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (s : Fin 3 → ℝ), Qᵀ * Q = 1 →
      strain (Q * diagonal s * Qᵀ) =
        Q * diagonal (fun i => (s i - σ * (∑ j, s j - s i)) / Y) * Qᵀ) :
    let K := Y / (3 * (1 - 2 * σ))
    let μ := Y / (2 * (1 + σ))
    (0 < K ∧ 0 < μ ∧ ∀ P : ℝ, trace (strain ((-P) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) = -P / K) ∧
    (∀ g : ℝ, g = μ * (2 * strain !![0, g, 0; g, 0, 0; 0, 0, 0] 0 1)) ∧
    (∀ s₁ s₂ s₃ : ℝ, strain (diagonal ![s₁, s₂, s₃]) 1 1 = 0 →
      strain (diagonal ![s₁, s₂, s₃]) 2 2 = 0 →
      s₂ = σ / (1 - σ) * s₁ ∧ s₃ = σ / (1 - σ) * s₁ ∧
      s₁ = (1 - σ) * Y / ((1 + σ) * (1 - 2 * σ)) * strain (diagonal ![s₁, s₂, s₃]) 0 0) ∧
    (Y = 9 * K * μ / (3 * K + μ) ∧ σ = (3 * K - 2 * μ) / (2 * (3 * K + μ))) ∧
    (∀ K' μ' : ℝ, 0 < K' → 0 < μ' → ∃! p : ℝ × ℝ, 0 < p.1 ∧ -1 < p.2 ∧ p.2 < 1 / 2 ∧
      p.1 / (3 * (1 - 2 * p.2)) = K' ∧ p.1 / (2 * (1 + p.2)) = μ') ∧
    Tendsto (fun τ : ℝ => Y / (3 * (1 - 2 * τ))) (𝓝[<] (1 / 2)) atTop ∧
    Tendsto (fun τ : ℝ => Y / (2 * (1 + τ))) (𝓝[>] (-1)) atTop

end WantedExt.Physics
