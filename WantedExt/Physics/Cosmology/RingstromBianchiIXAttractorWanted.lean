/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Ringström's Bianchi IX attractor theorem -/

open Filter
open scoped Topology

@[expose] public section

noncomputable section

namespace WantedExt.Physics.Cosmology

/-- The Wainwright–Hsu equations of Bianchi class A with an orthogonal perfect fluid
`p = (γ - 1)ρ`, for the state `X = (Σ₊, Σ₋, N₁, N₂, N₃, Ω)` (indices `0, …, 5`), with
`q = 2(Σ₊² + Σ₋²) + ½(3γ - 2)Ω`, `S₊ = ½((N₂ - N₃)² - N₁(2N₁ - N₂ - N₃))`,
`S₋ = (√3/2)(N₃ - N₂)(N₁ - N₂ - N₃)`:
`Σ₊' = -(2 - q)Σ₊ - S₊`, `Σ₋' = -(2 - q)Σ₋ - S₋`, `N₁' = (q - 4Σ₊)N₁`,
`N₂' = (q + 2Σ₊ + 2√3 Σ₋)N₂`, `N₃' = (q + 2Σ₊ - 2√3 Σ₋)N₃`, `Ω' = (2q - (3γ - 2))Ω`. -/
def cosmoWainwrightHsu (γ : ℝ) (X : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let Sp := X 0
  let Sm := X 1
  let N₁ := X 2
  let N₂ := X 3
  let N₃ := X 4
  let Ω := X 5
  let q := 2 * (Sp ^ 2 + Sm ^ 2) + (3 * γ - 2) / 2 * Ω
  ![-(2 - q) * Sp - ((N₂ - N₃) ^ 2 - N₁ * (2 * N₁ - N₂ - N₃)) / 2,
    -(2 - q) * Sm - Real.sqrt 3 / 2 * (N₃ - N₂) * (N₁ - N₂ - N₃),
    (q - 4 * Sp) * N₁,
    (q + 2 * Sp + 2 * Real.sqrt 3 * Sm) * N₂,
    (q + 2 * Sp - 2 * Real.sqrt 3 * Sm) * N₃,
    (2 * q - (3 * γ - 2)) * Ω]

/-- The Hamiltonian constraint of the Wainwright–Hsu variables:
`Ω + Σ₊² + Σ₋² + ¾(N₁² + N₂² + N₃² - 2N₁N₂ - 2N₂N₃ - 2N₃N₁) = 1`. -/
def cosmoWHConstraint (X : Fin 6 → ℝ) : Prop :=
  X 5 + X 0 ^ 2 + X 1 ^ 2 +
      3 / 4 * (X 2 ^ 2 + X 3 ^ 2 + X 4 ^ 2 - 2 * X 2 * X 3 - 2 * X 3 * X 4 - 2 * X 4 * X 2) = 1

end WantedExt.Physics.Cosmology

end

end

namespace WantedExt.Physics.Cosmology

/-- **Ringström's Bianchi IX attractor theorem.** Units `c = 8πG = 1`. A Bianchi IX
cosmology (vacuum, or with an orthogonal perfect fluid `p = (γ - 1)ρ`, `2/3 < γ < 2`) in
expansion-normalized Wainwright–Hsu variables `Σ± = σ±/H`, `Nᵢ = nᵢ/H` with `nᵢ > 0`,
`Ω = ρ/(3H²) ≥ 0`, and time `τ` with `dt/dτ = 1/H` is a solution
`X = (Σ₊, Σ₋, N₁, N₂, N₃, Ω)` of `X' = cosmoWainwrightHsu γ X` satisfying the constraint
`cosmoWHConstraint`; the initial singularity is `τ → -∞` (solutions exist for all `τ ≤ τ₀`).
Vacuum is the invariant set `Ω = 0`, on which `γ` does not enter. The solution is of Taub type
when it lies in one of the invariant sets `N₂ = N₃, Σ₋ = 0`; `N₃ = N₁, Σ₋ = √3 Σ₊`;
`N₁ = N₂, Σ₋ = -√3 Σ₊` (the images of the first under the cyclic permutation of the axes).
For every solution not of Taub type,
`Ω + N₁N₂ + N₂N₃ + N₃N₁ → 0` as `τ → -∞`: the solution converges to the attractor
`{Ω = 0, NᵢNⱼ = 0 (i ≠ j)}`, the closure of the vacuum Bianchi II states (the Kasner circle and
the Bianchi II vacuum orbits).

Sources: H. Ringström, "The Bianchi IX attractor", Annales Henri Poincaré 2 (2001), 405–500,
https://arxiv.org/abs/gr-qc/0006035, main theorem; J. Wainwright and G. F. R. Ellis (eds.),
*Dynamical Systems in Cosmology*, Cambridge University Press, 1997, ISBN 978-0-521-55457-2,
Chapter 6 (equations of Bianchi class A in expansion-normalized variables). -/
public theorem_wanted ringstrom_bianchi_ix_attractor (γ : ℝ) (hγ₁ : 2 / 3 < γ) (hγ₂ : γ < 2)
    (τ₀ : ℝ) (X : ℝ → Fin 6 → ℝ)
    (hX : ∀ τ ≤ τ₀, HasDerivAt X (cosmoWainwrightHsu γ (X τ)) τ)
    (hcon : ∀ τ ≤ τ₀, cosmoWHConstraint (X τ))
    (hN : ∀ τ ≤ τ₀, 0 < X τ 2 ∧ 0 < X τ 3 ∧ 0 < X τ 4) (hΩ : ∀ τ ≤ τ₀, 0 ≤ X τ 5)
    (hTaub₁ : ¬ (X τ₀ 3 = X τ₀ 4 ∧ X τ₀ 1 = 0))
    (hTaub₂ : ¬ (X τ₀ 4 = X τ₀ 2 ∧ X τ₀ 1 = Real.sqrt 3 * X τ₀ 0))
    (hTaub₃ : ¬ (X τ₀ 2 = X τ₀ 3 ∧ X τ₀ 1 = -(Real.sqrt 3 * X τ₀ 0))) :
    Tendsto (fun τ => X τ 5 + X τ 2 * X τ 3 + X τ 3 * X τ 4 + X τ 4 * X τ 2) atBot (𝓝 0)

end WantedExt.Physics.Cosmology
