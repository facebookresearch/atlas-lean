/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The cell–ECM mechanical model with a linear viscoelastic constitutive law

Derivatives, fluxes, stresses and the linear viscoelastic operator of the cell–ECM mechanical model
of Villa, Chaplain, Gerisch and Lorenzi, and the model itself on a bounded interval with the
source's boundary conditions (`IsSolution`).

## Implementation notes

The declarations keep the namespace `WantedExt.Biology.CellECMViscoelasticWanted` of the module
`WantedExt.Biology.CellECMViscoelasticWanted`, where the helpers were first stated; that module
imports this one for its wanted statement on a circle.

## References

* C. Villa, M. A. J. Chaplain, A. Gerisch, T. Lorenzi, "Mechanical models of pattern and form in
  biological tissues: the role of stress–strain constitutive equations", Bulletin of Mathematical
  Biology 83 (2021), https://doi.org/10.1007/s11538-021-00912-5, Sections 2.2 and 3.
-/

open scoped ContDiff

@[expose] public section

namespace WantedExt.Biology.CellECMViscoelasticWanted

/-- Iterated `x`-derivative of order `k` of a time-space field, holding time fixed.
A derivative that does not exist is taken as `0`. -/
noncomputable def spaceDerivN : ℕ → (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ
  | 0, f => f
  | k + 1, f => fun t x => deriv (fun y => spaceDerivN k f t y) x

/-- First `x`-derivative `∂_x f`, holding time fixed.
A derivative that does not exist is taken as `0`. -/
noncomputable def spaceDeriv (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := spaceDerivN 1 f

/-- Second `x`-derivative `∂_{xx} f`, holding time fixed.
A derivative that does not exist is taken as `0`. -/
noncomputable def spaceDeriv2 (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := spaceDerivN 2 f

/-- First time derivative `∂_t f` at `(t, x)`, holding space fixed.
A derivative that does not exist is taken as `0`. -/
noncomputable def timeDeriv (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := deriv (fun s => f s x) t

/-- Second time derivative `∂_{tt} f` at `(t, x)`, holding space fixed.
A derivative that does not exist is taken as `0`. -/
noncomputable def timeDeriv2 (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s => timeDeriv f s x) t

/-- Linear viscoelastic time operator `L_c = c₂ ∂_{tt} + c₁ ∂_t + c₀` applied to `f`.
A derivative that does not exist is taken as `0`. -/
noncomputable def viscoOp (c₂ c₁ c₀ : ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  c₂ * timeDeriv2 f t x + c₁ * timeDeriv f t x + c₀ * f t x

/-- Cell flux `D ∂_x n - n (α ∂_x ρ + ∂_t u)`: diffusion, haptotaxis and advection.
A derivative that does not exist is taken as `0`. -/
noncomputable def cellFlux (D α : ℝ) (n ρ u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  D * spaceDeriv n t x - n t x * (α * spaceDeriv ρ t x + timeDeriv u t x)

/-- ECM flux `ρ ∂_t u`: pure advection with the continuum velocity.
A derivative that does not exist is taken as `0`. -/
noncomputable def ecmFlux (ρ u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ρ t x * timeDeriv u t x

/-- Cell traction stress `(τ n / (1 + λ n²)) (ρ + β ∂_{xx} ρ)`. The quotient is taken as `0` where
`1 + λ n² = 0`, which never happens for `λ ≥ 0`, and a derivative that does not exist as `0`. -/
noncomputable def tractionStress (τ lam β : ℝ) (n ρ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (τ * n t x / (1 + lam * (n t x) ^ 2)) * (ρ t x + β * spaceDeriv2 ρ t x)

/-- External tethering force `F = -s u` of the substratum. -/
noncomputable def tetherForce (s : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  -s * u t x

/-- **Cell–ECM mechanical model with a linear viscoelastic constitutive law.** `n`, `ρ` and `u`
solve the model of Villa, Chaplain, Gerisch and Lorenzi on `x ∈ [ell, L]`, `t ∈ [0, T]`: the
system of equations (10), (11) and (16) of the source with its boundary conditions (17). Here
`n` and `ρ` are the normalized cell and ECM densities, nonnegative on `[0, T] × [ell, L]`, and `u`
is the displacement of the cell–ECM continuum; the fields are smooth on an open set containing
`[0, T] × [ell, L]`. The parameters satisfy `ell < L`, `T > 0`, `a₂, a₁, a₀, b₂, b₁, b₀ ≥ 0`,
`D > 0` (cell motility), `α > 0` (haptotactic sensitivity), `r > 0` (logistic growth rate),
`τ > 0` (mean traction per cell), `λ ≥ 0` (contact inhibition of traction) and `s > 0` (elastic
modulus of the substratum); the long-range traction constant `β` is unrestricted. With
`L_c = c₂ ∂_{tt} + c₁ ∂_t + c₀` and the cell traction stress
`σ_c = (τ n / (1 + λ n²)) (ρ + β ∂_{xx} ρ)`, at every `t ∈ [0, T]` and `x ∈ [ell, L]`:

* cells diffuse, move up ECM gradients, are advected with velocity `∂_t u` and grow logistically,
  `∂_t n = ∂_x [D ∂_x n - n (α ∂_x ρ + ∂_t u)] + r n (1 - n)`;
* the ECM is advected, `∂_t ρ = -∂_x (ρ ∂_t u)`;
* the displacement solves `L_b[∂_{xx} u] = L_a[s ρ u - ∂_x σ_c]`, which the source obtains by
  applying `L_a` to the force balance `∂_x (σ_c + σ_m) + ρ F = 0` with tethering force `F = -s u`
  and matrix stress `σ_m` given by the linear viscoelastic law `L_a[σ_m] = L_b[∂_x u]`;

and at every `t ∈ [0, T]` the boundary conditions `n(t, ell) = n(t, L)`,
`∂_x n(t, ell) = ∂_x n(t, L)`, `ρ(t, ell) = ρ(t, L)`, `∂_{xx} ρ(t, ell) = ∂_{xx} ρ(t, L)`,
`u(t, ell) = u(t, L)` and `∂_x u(t, ell) = ∂_x u(t, L)` hold. No initial condition is imposed.

Source: C. Villa, M. A. J. Chaplain, A. Gerisch, T. Lorenzi, "Mechanical models
of pattern and form in biological tissues: the role of stress–strain
constitutive equations", Bulletin of Mathematical Biology 83 (2021),
https://doi.org/10.1007/s11538-021-00912-5, Section 2.2, equations (7)–(8); Section 3,
equations (10)–(17) and the boundary conditions (17) of Section 3.4. -/
structure IsSolution (a₂ a₁ a₀ b₂ b₁ b₀ D α r τ lam β s ell L T : ℝ)
    (n ρ u : ℝ → ℝ → ℝ) : Prop where
  domain : ell < L ∧ 0 < T
  coefficients : 0 ≤ a₂ ∧ 0 ≤ a₁ ∧ 0 ≤ a₀ ∧ 0 ≤ b₂ ∧ 0 ≤ b₁ ∧ 0 ≤ b₀
  parameters : 0 < D ∧ 0 < α ∧ 0 < r ∧ 0 < τ ∧ 0 ≤ lam ∧ 0 < s
  smooth : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Set.Icc 0 T ×ˢ Set.Icc ell L ⊆ U ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => n p.1 p.2) U ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ρ p.1 p.2) U ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2) U
  nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc ell L, 0 ≤ n t x ∧ 0 ≤ ρ t x
  cell : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc ell L, timeDeriv n t x =
    spaceDeriv (fun t x => cellFlux D α n ρ u t x) t x + r * n t x * (1 - n t x)
  ecm : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc ell L, timeDeriv ρ t x =
    -spaceDeriv (fun t x => ecmFlux ρ u t x) t x
  displacement : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc ell L,
    viscoOp b₂ b₁ b₀ (fun t x => spaceDeriv2 u t x) t x =
      viscoOp a₂ a₁ a₀ (fun t x => s * ρ t x * u t x
        - spaceDeriv (fun t x => tractionStress τ lam β n ρ t x) t x) t x
  boundary : ∀ t ∈ Set.Icc 0 T,
    n t ell = n t L ∧ spaceDeriv n t ell = spaceDeriv n t L ∧
    ρ t ell = ρ t L ∧ spaceDeriv2 ρ t ell = spaceDeriv2 ρ t L ∧
    u t ell = u t L ∧ spaceDeriv u t ell = spaceDeriv u t L

end WantedExt.Biology.CellECMViscoelasticWanted
