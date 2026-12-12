/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Cell–ECM mechanical model with a linear viscoelastic constitutive law -/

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

/-- **Viscoelastic cell–ECM model on a circle: closed equation and periodicity.** On `x ∈ [ell, L]`
and `t ∈ [0, T]` with `T > 0`, `n` and `ρ` are the normalized cell and ECM densities and `u` is the
displacement of the cell–ECM continuum. The generic four-parameter linear viscoelastic law
`L_a[σ] = L_b[ε]` with nonnegative coefficients contains the linear elastic, viscous, Kelvin–Voigt,
Maxwell, standard-linear-solid and Jeffrey laws; the source requires a positive elastic modulus and
viscosity (`E > 0`, `η > 0`), so each specialization assumes strict positivity of its moduli and
viscosities. Cells diffuse with motility `D > 0`, move up ECM gradients with haptotactic sensitivity
`α > 0`, are advected with the continuum velocity `∂_t u`, and grow logistically with rate `r > 0`;
the ECM is advected. At low Reynolds number the force balance `∂_x (σ_c + σ_m) + ρ F = 0` holds with
cell traction stress `σ_c` (traction parameter `τ > 0`, `λ ≥ 0`), tethering force `F = -s u`
(`s > 0`) and matrix stress `σ_m` satisfying `L_a[σ_m] = L_b[∂_x u]`; applying `L_a` to the force
balance gives the closed equation `L_b[∂_{xx} u] = L_a[s ρ u - ∂_x σ_c]`. The fields are smooth on
an open neighbourhood `U` of `[0, T] × ℝ` and periodic in `x` with period `L - ell` for
`t ∈ [0, T]`, i.e. the problem is posed on a circle of length `L - ell`, so all `x`-derivatives,
both fluxes and the total stress are periodic. The matrix stress is recorded as periodic in `x` as
part of that circle formulation. Mere endpoint equalities for `n`, `∂_x n`, `ρ`, `∂_{xx} ρ`, `u`,
`∂_x u` do not imply periodic fluxes, as the fields `n = 1`, `u = 0`, `ρ = 1 + x (1 - x)` on
`[0, 1]` show, correcting the printed boundary conditions (17).

Source: C. Villa, M. A. J. Chaplain, A. Gerisch, T. Lorenzi, "Mechanical models
of pattern and form in biological tissues: the role of stress–strain
constitutive equations", Bulletin of Mathematical Biology 83 (2021),
https://doi.org/10.1007/s11538-021-00912-5, Section 2.2, equations (1)–(9) and
Table 1; Section 3, equations (10)–(17); the model follows Murray, Oster and coworkers. -/
public theorem_wanted cell_ecm_viscoelastic_model
    (a₂ a₁ a₀ b₂ b₁ b₀ : ℝ)
    (ha₂ : 0 ≤ a₂) (ha₁ : 0 ≤ a₁) (ha₀ : 0 ≤ a₀)
    (hb₂ : 0 ≤ b₂) (hb₁ : 0 ≤ b₁) (hb₀ : 0 ≤ b₀)
    (D α r τ lam β s : ℝ)
    (hD : 0 < D) (hα : 0 < α) (hr : 0 < r) (hτ : 0 < τ) (hlam : 0 ≤ lam)
    (hs : 0 < s)
    (ell L : ℝ) (hℓL : ell < L)
    (T : ℝ) (hT : 0 < T)
    (U : Set (ℝ × ℝ)) (hUopen : IsOpen U)
    (hUsub : Set.prod (Set.Icc 0 T) Set.univ ⊆ U)
    (n ρ u σm : ℝ → ℝ → ℝ)
    (hn : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => n p.1 p.2) U)
    (hρ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ρ p.1 p.2) U)
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2) U)
    (hσm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => σm p.1 p.2) U)
    (hCell : ∀ t ∈ Set.Icc 0 T, ∀ x, timeDeriv n t x =
      spaceDeriv (fun t x => cellFlux D α n ρ u t x) t x
        + r * n t x * (1 - n t x))
    (hECM : ∀ t ∈ Set.Icc 0 T, ∀ x, timeDeriv ρ t x =
      -spaceDeriv (fun t x => ecmFlux ρ u t x) t x)
    (hForce : ∀ t ∈ Set.Icc 0 T, ∀ x, spaceDeriv
        (fun t x => tractionStress τ lam β n ρ t x + σm t x) t x
        + ρ t x * tetherForce s u t x = 0)
    (hMatrix : ∀ t ∈ Set.Icc 0 T, ∀ x, viscoOp a₂ a₁ a₀ σm t x
      = viscoOp b₂ b₁ b₀ (fun t x => spaceDeriv u t x) t x)
    (hnPer : ∀ t ∈ Set.Icc 0 T, Function.Periodic (n t) (L - ell))
    (hρPer : ∀ t ∈ Set.Icc 0 T, Function.Periodic (ρ t) (L - ell))
    (huPer : ∀ t ∈ Set.Icc 0 T, Function.Periodic (u t) (L - ell))
    (hσmPer : ∀ t ∈ Set.Icc 0 T, Function.Periodic (σm t) (L - ell))
    :
    (∀ t ∈ Set.Icc 0 T, ∀ x, viscoOp b₂ b₁ b₀ (fun t x => spaceDeriv2 u t x) t x =
      viscoOp a₂ a₁ a₀ (fun t x => s * ρ t x * u t x
        - spaceDeriv (fun t x => tractionStress τ lam β n ρ t x) t x) t x)
    ∧ (∀ k, ∀ t ∈ Set.Icc 0 T, Function.Periodic (spaceDerivN k n t) (L - ell)
      ∧ Function.Periodic (spaceDerivN k ρ t) (L - ell)
      ∧ Function.Periodic (spaceDerivN k u t) (L - ell))
    ∧ (∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x => cellFlux D α n ρ u t x) (L - ell)
      ∧ Function.Periodic (fun x => ecmFlux ρ u t x) (L - ell))
    ∧ (∀ t ∈ Set.Icc 0 T,
      Function.Periodic (fun x => tractionStress τ lam β n ρ t x) (L - ell)
      ∧ Function.Periodic
        (fun x => tractionStress τ lam β n ρ t x + σm t x) (L - ell))
    ∧ (∀ (E : ℝ) (hE : 0 < E), 0 ≤ E ∧ ∀ (σ ε : ℝ → ℝ → ℝ) (t x : ℝ),
      (viscoOp 0 0 1 σ t x = viscoOp 0 0 E ε t x) ↔ (σ t x = E * ε t x))
    ∧ (∀ (η : ℝ) (hη : 0 < η), 0 ≤ η ∧ ∀ (σ ε : ℝ → ℝ → ℝ) (t x : ℝ),
      (viscoOp 0 0 1 σ t x = viscoOp 0 η 0 ε t x)
        ↔ (σ t x = η * timeDeriv ε t x))
    ∧ (∀ (E η : ℝ) (hE : 0 < E) (hη : 0 < η), 0 ≤ E ∧ 0 ≤ η ∧
      ∀ (σ ε : ℝ → ℝ → ℝ) (t x : ℝ),
        (viscoOp 0 0 1 σ t x = viscoOp 0 η E ε t x) ↔
          (σ t x = E * ε t x + η * timeDeriv ε t x))
    ∧ (∀ (E η : ℝ) (hE : 0 < E) (hη : 0 < η), 0 ≤ 1 / E ∧ 0 ≤ 1 / η ∧
      ∀ (σ ε : ℝ → ℝ → ℝ) (t x : ℝ),
        (viscoOp 0 (1 / E) (1 / η) σ t x = viscoOp 0 1 0 ε t x) ↔
          ((1 / E) * timeDeriv σ t x + σ t x / η = timeDeriv ε t x))
    ∧ (∀ (E₁ E₂ η : ℝ) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hη : 0 < η),
      0 ≤ 1 / E₂ ∧ 0 ≤ (1 / η) * (1 + E₁ / E₂) ∧ 0 ≤ E₁ / η ∧
      ∀ (σ ε : ℝ → ℝ → ℝ) (t x : ℝ),
        (viscoOp 0 (1 / E₂) ((1 / η) * (1 + E₁ / E₂)) σ t x
          = viscoOp 0 1 (E₁ / η) ε t x) ↔
          ((1 / E₂) * timeDeriv σ t x + (1 / η) * (1 + E₁ / E₂) * σ t x
            = timeDeriv ε t x + (E₁ / η) * ε t x))
    ∧ (∀ (E η₁ η₂ : ℝ) (hE : 0 < E) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂),
      0 ≤ 1 + η₁ / η₂ ∧ 0 ≤ E / η₂ ∧ 0 ≤ η₁ ∧ 0 ≤ E ∧
      ∀ (σ ε : ℝ → ℝ → ℝ) (t x : ℝ),
        (viscoOp 0 (1 + η₁ / η₂) (E / η₂) σ t x
          = viscoOp η₁ E 0 ε t x) ↔
          ((1 + η₁ / η₂) * timeDeriv σ t x + (E / η₂) * σ t x
            = η₁ * timeDeriv2 ε t x + E * timeDeriv ε t x))
    ∧ (let n₀ : ℝ → ℝ → ℝ := fun _ _ => 1
      let u₀ : ℝ → ℝ → ℝ := fun _ _ => 0
      let ρ₀ : ℝ → ℝ → ℝ := fun _ x => 1 + x * (1 - x)
      (∀ t, n₀ t 0 = n₀ t 1 ∧ spaceDeriv n₀ t 0 = spaceDeriv n₀ t 1
        ∧ ρ₀ t 0 = ρ₀ t 1 ∧ spaceDeriv2 ρ₀ t 0 = spaceDeriv2 ρ₀ t 1
        ∧ u₀ t 0 = u₀ t 1 ∧ spaceDeriv u₀ t 0 = spaceDeriv u₀ t 1)
      ∧ (∀ t, spaceDeriv ρ₀ t 0 = 1 ∧ spaceDeriv ρ₀ t 1 = -1)
      ∧ ∀ t, n₀ t 0 * (α * spaceDeriv ρ₀ t 0)
        ≠ n₀ t 1 * (α * spaceDeriv ρ₀ t 1))

end WantedExt.Biology.CellECMViscoelasticWanted
