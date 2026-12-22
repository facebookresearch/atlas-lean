/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Saha ionization equilibrium -/

namespace WantedExt.Physics.RadiativeTransfer

open Real

@[expose] public section

/-- The Helmholtz free energy per unit volume of an ideal nondegenerate mixture of ions in stages
`r` (density `n₀`) and `r + 1` (density `n₁`) of one element, both of mass `mI`, and free
electrons (density `nₑ`, mass `mₑ`, spin degeneracy `2`), at temperature `T`, with internal
partition functions `U₀`, `U₁` and ionization energy `χ` (energies measured from the ground
state of stage `r`): `F = ∑ⱼ nⱼ kT (ln (nⱼ / (gⱼ Λⱼ)) - 1) + n₁ χ`, where `g = (U₀, U₁, 2)` and
`Λⱼ = (2π mⱼ k T / h²)^(3/2)`. -/
noncomputable def radSahaFreeEnergy (k h T mI me U₀ U₁ χ n₀ n₁ ne : ℝ) : ℝ :=
  let ΛI := (2 * π * mI * k * T / h ^ 2) ^ (3 / 2 : ℝ)
  let Λe := (2 * π * me * k * T / h ^ 2) ^ (3 / 2 : ℝ)
  n₀ * k * T * (Real.log (n₀ / (U₀ * ΛI)) - 1) + n₁ * k * T * (Real.log (n₁ / (U₁ * ΛI)) - 1) +
    ne * k * T * (Real.log (ne / (2 * Λe)) - 1) + n₁ * χ

end

/-- **Saha ionization equilibrium.** With Boltzmann and Planck constants `k, h > 0`, ion mass
`mI > 0`, electron mass `mₑ > 0`, temperature `T > 0`, partition functions `U₀, U₁ > 0` and
ionization energy `χ > 0`: for every total nucleus density `N > 0` and fixed charge offset
`Z ≥ 0` (`nₑ = n₁ + Z`), the free energy `radSahaFreeEnergy` has a unique minimizer among
positive densities with `n₀ + n₁ = N`, and it satisfies
`n₁ nₑ / n₀ = (2U₁/U₀) (2π mₑ kT/h²)^(3/2) exp (-χ/kT)`.
For pure hydrogen (`U₀ = U_H = 2`, `U₁ = U_p = 1`, `Z = 0`) the ionization fraction
`x = n₁/N` of the minimizer solves `x²/(1 - x) = (1/N)(2π mₑ kT/h²)^(3/2) exp (-χ/kT)`; this
equation has exactly one root `x ∈ (0, 1)` for every `N, T > 0`, and the root increases with `T`.

Sources: M. N. Saha, "Ionization in the solar chromosphere", Philosophical Magazine 40 (1920),
472–488, doi:10.1080/14786441008636148; G. B. Rybicki and A. P. Lightman, *Radiative Processes
in Astrophysics*, Wiley (1979), ISBN 0-471-82759-2. -/
public theorem_wanted saha_ionization_equilibrium (k h mI me χ : ℝ) (hk : 0 < k) (hh : 0 < h)
    (hmI : 0 < mI) (hme : 0 < me) (hχ : 0 < χ) :
    let Λe : ℝ → ℝ := fun T => (2 * π * me * k * T / h ^ 2) ^ (3 / 2 : ℝ)
    let Adm : ℝ → ℝ → Set (ℝ × ℝ × ℝ) := fun N Z =>
      {n | 0 < n.1 ∧ 0 < n.2.1 ∧ 0 < n.2.2 ∧ n.1 + n.2.1 = N ∧ n.2.2 = n.2.1 + Z}
    let xEq : ℝ → ℝ → ℝ → Prop := fun N T x =>
      x ^ 2 / (1 - x) = (1 / N) * Λe T * Real.exp (-(χ / (k * T)))
    -- the Saha equation from free-energy minimization
    (∀ T U₀ U₁ N Z : ℝ, 0 < T → 0 < U₀ → 0 < U₁ → 0 < N → 0 ≤ Z →
      ∃! n : ℝ × ℝ × ℝ, n ∈ Adm N Z ∧
        (∀ n' ∈ Adm N Z, radSahaFreeEnergy k h T mI me U₀ U₁ χ n.1 n.2.1 n.2.2 ≤
          radSahaFreeEnergy k h T mI me U₀ U₁ χ n'.1 n'.2.1 n'.2.2) ∧
        n.2.1 * n.2.2 / n.1 = 2 * U₁ / U₀ * Λe T * Real.exp (-(χ / (k * T)))) ∧
    -- pure hydrogen
    (∀ T N : ℝ, 0 < T → 0 < N → ∀ n ∈ Adm N 0,
      (∀ n' ∈ Adm N 0, radSahaFreeEnergy k h T mI me 2 1 χ n.1 n.2.1 n.2.2 ≤
        radSahaFreeEnergy k h T mI me 2 1 χ n'.1 n'.2.1 n'.2.2) → xEq N T (n.2.1 / N)) ∧
    (∀ T N : ℝ, 0 < T → 0 < N → ∃! x : ℝ, x ∈ Set.Ioo 0 1 ∧ xEq N T x) ∧
    (∀ N T₁ T₂ x₁ x₂ : ℝ, 0 < N → 0 < T₁ → T₁ < T₂ → x₁ ∈ Set.Ioo 0 1 → x₂ ∈ Set.Ioo 0 1 →
      xEq N T₁ x₁ → xEq N T₂ x₂ → x₁ < x₂)

end WantedExt.Physics.RadiativeTransfer
