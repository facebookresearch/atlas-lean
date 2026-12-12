/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.FluidDynamics.FiniteVolumeInventory

@[expose] public section

namespace MathlibExt.Analysis.Numerical

/-- Face fluxes for the nonperiodic upwind–diffusion pipe scheme on `N` cells.
For `N > 0`, the inlet flux is `a * g - D * (u 0 - g) / dx`. For each non-last cell
`i`, its right-face flux is `a * u i - D * (u (i + 1) - u i) / dx`. The outlet flux
is `a * u last` (zero diffusive gradient). For `N = 0` there is just one face; its
flux is `a * g` and no cell value is read. -/
noncomputable def nonperiodicUpwindDiffusionFlux {N : ℕ} (u : Fin N → ℝ)
    (dx a D g : ℝ) : Fin (N + 1) → ℝ :=
  Fin.cases
    (a * g - D * ((if h : 0 < N then u ⟨0, h⟩ else g) - g) / dx)
    (fun i => a * u i - D * ((if h : i.val + 1 < N then u ⟨i.val + 1, h⟩ else u i) - u i) / dx)

/-- One explicit nonperiodic upwind–diffusion pipe step:
`u i - dt / dx * (F i.succ - F i.castSucc)` with
`F = nonperiodicUpwindDiffusionFlux u dx a D g`, the conservative finite-volume
update with no reaction term. -/
noncomputable def nonperiodicUpwindDiffusionStep {N : ℕ} (u : Fin N → ℝ)
    (dx dt a D g : ℝ) : Fin N → ℝ :=
  fun i => u i - dt / dx * (nonperiodicUpwindDiffusionFlux u dx a D g i.succ -
    nonperiodicUpwindDiffusionFlux u dx a D g i.castSucc)

/-- **Positivity of a nonperiodic upwind–diffusion pipe scheme.** On `N ≥ 2` cells
of width `dx > 0`, with time step `dt > 0`, velocity `a ≥ 0`, diffusivity `D ≥ 0`,
no reaction, inlet concentration `g ≥ 0` and zero diffusive gradient at the outlet,
let `ν = a * dt / dx` and `μ = D * dt / dx ^ 2`. The three update rows are:
* First cell: `(1 - ν - 2 * μ) * u 0 + μ * u 1 + (ν + μ) * g`.
* Interior cells, `1 ≤ i < N - 1`:
  `(ν + μ) * u (i - 1) + (1 - ν - 2 * μ) * u i + μ * u (i + 1)`.
* Last cell: `(ν + μ) * u (N - 2) + (1 - ν - μ) * u (N - 1)`.

For every cell data function, the width-weighted inventory identity is
`(∑ i, dx * u⁺ᵢ) - (∑ i, dx * uᵢ) = dt * (F₀ - F_N)`.
This is the constant-width, zero-source specialization of
`FluidDynamics.FiniteVolumeInventory.nonperiodic_inventory_balance` and needs no CFL bound.
Under `ν + 2 * μ ≤ 1`, all update coefficients are nonnegative, so nonnegative
cell data stay nonnegative. The scheme is not periodic; implicit schemes,
convergence and reaction steps are outside this result.

Sources: L. R. Hellevik, *Numerical Methods for Engineers*, NTNU, §7.3, criterion for
positive coefficients, Equations (7.18)–(7.21),
https://leifh.folk.ntnu.no/teaching/tkt4140/; *Numerical Methods I*, University of
Münster, Chapter 2 (advection equation), §2.2, upwind schemes and the CFL condition (2.7),
https://www.uni-muenster.de/imperia/md/content/physik_tp/lectures/ws2016-2017/num_methods_i/advection.pdf.
-/
theorem_wanted nonperiodic_upwind_diffusion_scheme_properties {N : ℕ}
    (hN : 2 ≤ N) {dx dt a D g : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (ha : 0 ≤ a) (hD : 0 ≤ D) (hg : 0 ≤ g) :
    let ν := a * dt / dx
    let μ := D * dt / dx ^ 2
    (∀ (u : Fin N → ℝ) (i : Fin N), i.val = 0 →
      nonperiodicUpwindDiffusionStep u dx dt a D g i =
        (1 - ν - 2 * μ) * u i + μ * u ⟨1, by omega⟩ + (ν + μ) * g) ∧
    (∀ (u : Fin N → ℝ) (i : Fin N) (_hlo : 1 ≤ i.val) (_hhi : i.val + 1 < N),
      nonperiodicUpwindDiffusionStep u dx dt a D g i =
        (ν + μ) * u ⟨i.val - 1, by have := i.isLt; omega⟩ +
        (1 - ν - 2 * μ) * u i + μ * u ⟨i.val + 1, by omega⟩) ∧
    (∀ (u : Fin N → ℝ) (i : Fin N), i.val + 1 = N →
      nonperiodicUpwindDiffusionStep u dx dt a D g i =
        (ν + μ) * u ⟨i.val - 1, by have := i.isLt; omega⟩ + (1 - ν - μ) * u i) ∧
    (∀ (u : Fin N → ℝ),
      nonperiodicUpwindDiffusionFlux u dx a D g 0 =
        a * g - D * (u ⟨0, by omega⟩ - g) / dx) ∧
    (∀ (u : Fin N → ℝ) (i : Fin N) (_h : i.val + 1 < N),
      nonperiodicUpwindDiffusionFlux u dx a D g i.succ =
        a * u i - D * (u ⟨i.val + 1, by omega⟩ - u i) / dx) ∧
    (∀ (u : Fin N → ℝ),
      nonperiodicUpwindDiffusionFlux u dx a D g (Fin.last N) =
        a * u ⟨N - 1, by omega⟩) ∧
    (∀ (u : Fin N → ℝ),
      (∑ i, dx * nonperiodicUpwindDiffusionStep u dx dt a D g i) -
        (∑ i, dx * u i) =
        dt * (nonperiodicUpwindDiffusionFlux u dx a D g 0 -
          nonperiodicUpwindDiffusionFlux u dx a D g (Fin.last N))) ∧
    ∀ (hcfl : ν + 2 * μ ≤ 1),
    (0 ≤ ν ∧ 0 ≤ μ ∧ 0 ≤ 1 - ν - 2 * μ ∧ 0 ≤ ν + μ ∧ 0 ≤ 1 - ν - μ) ∧
    (∀ (u : Fin N → ℝ), (∀ i, 0 ≤ u i) →
      ∀ i, 0 ≤ nonperiodicUpwindDiffusionStep u dx dt a D g i)

end MathlibExt.Analysis.Numerical
