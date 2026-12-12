/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Domains.Chemistry.ElectronicStructure.ElectronicStructureModels

/-! # Fefferman–Seco and Dirac–Schwinger `Z^{5/3}` atomic energy asymptotics -/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure

open Filter MeasureTheory

/-- `ρ₁` minimizes the neutral Thomas–Fermi functional of the `Z = 1` atom (nucleus at the
origin, `q = 2`, `γ₂ = (3/10)(3π²)^{2/3}`): it is admissible, `∫ ρ₁ = 1`, and
`𝓔^TF(ρ₁) = E^TF(Z = 1)`. -/
def IsUnitTFAtomMinimizer (ρ : Position → ℝ) : Prop :=
  IsTFDensity ρ ∧ ∫ x, ρ x = 1 ∧
    thomasFermiFunctional 2 (fun _ : Fin 1 => 1) (fun _ => 0) ρ =
      neutralTFEnergy 2 (fun _ : Fin 1 => 1) (fun _ => 0)

/-- The Thomas–Fermi coefficient `c_TF = -E^TF(Z = 1) ≈ 0.7687` for `q = 2`. -/
def thomasFermiCoefficient : ℝ :=
  -neutralTFEnergy 2 (fun _ : Fin 1 => 1) (fun _ => 0)

/-- Dirac's exchange constant `c_D = (3/4)(3/π)^{1/3}`. -/
def diracExchangeConstant : ℝ :=
  (3 / 4) * (3 / Real.pi) ^ (1 / 3 : ℝ)

/-- The Dirac–Schwinger coefficient `c_DS = (11/9) c_D ∫ ρ₁^{4/3} ≈ 0.2699`, computed from a
density `ρ₁` (the unit Thomas–Fermi atom minimizer in the theorem below). -/
def diracSchwingerCoefficient (ρ : Position → ℝ) : ℝ :=
  (11 / 9) * diracExchangeConstant * ∫ x, ρ x ^ (4 / 3 : ℝ)

/-- The Fefferman–Seco three-term expansion. Hartree atomic units (kinetic energy `-½ Δ`),
`q = 2` spin states, neutral atom with nucleus of charge `Z` at the origin:
`E(Z) = inf spec H_Z` with
`H_Z = ∑ᵢ (-½ Δᵢ - Z/|xᵢ|) + ∑_{i<j} |xᵢ - xⱼ|⁻¹` on `L²_as((ℝ³ × {1, 2})^Z)`. The minimizer
`ρ₁` of the neutral `Z = 1` Thomas–Fermi atom exists, and for any such minimizer there is
`ε > 0` with `E(Z) = -c_TF Z^{7/3} + ½ Z² - c_DS Z^{5/3} + O(Z^{5/3-ε})` as `Z → ∞`, where
`c_DS = (11/9) c_D ∫ ρ₁^{4/3}`. The Scott coefficient `½ = q/4` refers to `-½ Δ` and `q = 2`;
in the spinless `-Δ` normalization of the source it is `1/8`.

Sources: C. L. Fefferman and L. A. Seco, *On the energy of a large atom*, Bulletin of the
American Mathematical Society 23 (1990), no. 2, 525–530,
https://doi.org/10.1090/s0273-0979-1990-15969-5. -/
public theorem_wanted fefferman_seco_expansion :
    (∃ ρ₁ : Position → ℝ, IsUnitTFAtomMinimizer ρ₁) ∧
    ∀ ρ₁ : Position → ℝ, IsUnitTFAtomMinimizer ρ₁ →
      ∃ ε : ℝ, 0 < ε ∧
        Asymptotics.IsBigO atTop
          (fun Z : ℕ =>
            clampedNucleiEnergy 2 Z (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) -
              (-thomasFermiCoefficient * (Z : ℝ) ^ (7 / 3 : ℝ) + (1 / 2) * (Z : ℝ) ^ 2 -
                diracSchwingerCoefficient ρ₁ * (Z : ℝ) ^ (5 / 3 : ℝ)))
          (fun Z : ℕ => (Z : ℝ) ^ (5 / 3 - ε))

end WantedExt.Chemistry.ElectronicStructure
