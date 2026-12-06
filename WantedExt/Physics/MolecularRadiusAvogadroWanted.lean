/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Molecular radius and Avogadro's number from viscosity and diffusion -/

namespace WantedExt.Physics

/-- Let `R, T, η, D, M, c, κ > 0` be the gas constant, temperature, solvent viscosity,
measured solute diffusion coefficient, solute molar mass, solute mass per unit solution volume,
and measured relative viscosity increment. For rigid spherical molecules of radius `a > 0`
and Avogadro number `N_A > 0`, the volume fraction is
`φ = (c * N_A / M) * (4 * π * a ^ 3 / 3)`. The dilute viscosity law
`η* = η * (1 + β * φ)` and `κ = η* / η - 1` reduce to `κ = β * φ` because `η > 0`.
The Stokes–Einstein relation is `D = R * T / (6 * π * η * a * N_A)`, equivalently
`D = k_B * T / (6 * π * η * a)` with `k_B = R / N_A`.

For every coefficient `β > 0`, exactly one positive pair satisfies these two model equations.
Writing `q = R * T / (6 * π * η * D)`, that pair is
`a = sqrt (3 * M * κ / (4 * π * β * c * q))` and `N_A = q / a`.
For the primary coefficient `β = 5/2`, the radius is
`sqrt (3 * M * κ / (10 * π * c * q))`. On the same measured data, the inferred
Avogadro number is proportional to `sqrt β`; in particular, replacing `β = 1` by `β = 5/2`
multiplies it by `sqrt (5/2)`.

Sources: A. Einstein, *Eine neue Bestimmung der Moleküldimensionen*, Annalen der Physik
324 (1906), 289–306, https://doi.org/10.1002/andp.19063240204; A. Einstein,
*Berichtigung zu meiner Arbeit: „Eine neue Bestimmung der Moleküldimensionen“*,
Annalen der Physik 339 (1911), 591–592, https://doi.org/10.1002/andp.19113390313;
M. Duerinckx and A. Gloria, *On Einstein's Effective Viscosity Formula*, Memoirs of the
European Mathematical Society (2023), https://doi.org/10.4171/MEMS/7,
https://arxiv.org/abs/2008.03837v3, Section 1.1; E. Axpe et al., *A multiscale model for
solute diffusion in hydrogels*, Macromolecules 52 (2019), 6889–6897,
https://doi.org/10.1021/acs.macromol.9b00753,
https://pmc.ncbi.nlm.nih.gov/articles/PMC6764024/, Model Formulation, Eq. (1). -/
public theorem_wanted molecular_radius_avogadro {R T η D M c κ : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hη : 0 < η) (hD : 0 < D)
    (hM : 0 < M) (hc : 0 < c) (hκ : 0 < κ) :
    let q : ℝ := R * T / (6 * Real.pi * η * D)
    let radius : ℝ → ℝ := fun β =>
      Real.sqrt (3 * M * κ / (4 * Real.pi * β * c * q))
    let avogadro : ℝ → ℝ := fun β => q / radius β
    let model : ℝ → ℝ × ℝ → Prop := fun β p =>
      0 < p.1 ∧ 0 < p.2 ∧
        κ = β * ((c * p.2 / M) * (4 * Real.pi * p.1 ^ 3 / 3)) ∧
        D = R * T / (6 * Real.pi * η * p.1 * p.2)
    (∀ β : ℝ, 0 < β →
      (∃! p : ℝ × ℝ, model β p) ∧ model β (radius β, avogadro β)) ∧
    radius (5 / 2) = Real.sqrt (3 * M * κ / (10 * Real.pi * c * q)) ∧
    (∀ β : ℝ, 0 < β → avogadro β = Real.sqrt β * avogadro 1) ∧
    avogadro (5 / 2) = Real.sqrt (5 / 2) * avogadro 1

end WantedExt.Physics
