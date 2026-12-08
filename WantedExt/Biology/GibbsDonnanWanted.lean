/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.MembraneCable
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Fin

/-!
# Two-compartment Gibbs–Donnan equilibrium

Two bulk-electroneutral ideal electrolyte solutions at common temperature and fixed
compartment volumes, separated by a permselective membrane, are in Gibbs–Donnan
equilibrium when both compartments are electrically neutral and every permeating ion
species has equal molar electrochemical potential across the membrane. With prescribed
total ion amounts, a mass-balanced equilibrium additionally satisfies ion mass balance
for every permeating species.

Sources: J. Waniewski, M. Pietribiasi and L. Pstras, "Calculation of the Gibbs–Donnan
factors for multi-ion solutions with non-permeating charge on both sides of a
permselective membrane", Scientific Reports 11 (2021), 22150,
https://doi.org/10.1038/s41598-021-00899-y.
-/

@[expose] public section

namespace WantedExt.Biology.GibbsDonnanWanted

open MathlibExt.Biology.Biophysics.MembraneCable

/-- Setup (domain) conditions of the two-compartment Gibbs–Donnan model: `n ≥ 1` fully
dissociated permeating ion species with nonzero integer valences `z`, positive physical
constants `R, T, F` (gas constant, absolute temperature, Faraday constant), and positive
ideal concentrations `c₁`, `c₂` in the two compartments.

Source: Waniewski, Pietribiasi and Pstras, Scientific Reports 11 (2021), 22150,
"The Gibbs–Donnan theory for multi-ion solutions" (model setup). -/
def GibbsDonnanSetup (n : ℕ) (z : Fin n → ℤ) (c₁ c₂ : Fin n → ℝ)
    (R T F : ℝ) : Prop :=
  1 ≤ n ∧ (∀ i, z i ≠ 0) ∧ 0 < R ∧ 0 < T ∧ 0 < F ∧
  (∀ i, 0 < c₁ i) ∧ (∀ i, 0 < c₂ i)

/-- **Two-compartment Gibbs–Donnan equilibrium.** For `n` fully dissociated permeating ion
species with nonzero integer valences `z`, positive ideal concentrations `c₁`, `c₂` in the
two compartments, fixed non-permeating charge equivalents `Q₁`, `Q₂`, positive constants
`R, T, F`, per-species standard chemical potentials `μ₀` (common to both compartments) and
electric potentials `φ₁`, `φ₂`, the configuration is an equilibrium when the setup
conditions hold (`GibbsDonnanSetup`), both compartments are bulk-electroneutral
(`(∑ i, z i * c i) + Q = 0` in each) and every species has equal molar electrochemical
potential (`electrochemicalPotential`) across the membrane. The membrane potential is
`Δφ = φ₂ - φ₁`. Hydrostatic-pressure differences, solvent volume shifts, ion pairing and
active transport are neglected.

Source: Waniewski, Pietribiasi and Pstras, Scientific Reports 11 (2021), 22150,
"The Gibbs–Donnan theory for multi-ion solutions", Eqs. (1)–(4). -/
def IsGibbsDonnanEquilibrium (n : ℕ) (z : Fin n → ℤ)
    (c₁ c₂ : Fin n → ℝ) (Q₁ Q₂ : ℝ) (R T F : ℝ) (μ₀ : Fin n → ℝ)
    (φ₁ φ₂ : ℝ) : Prop :=
  GibbsDonnanSetup n z c₁ c₂ R T F ∧
  (∑ i, (z i : ℝ) * c₁ i) + Q₁ = 0 ∧
  (∑ i, (z i : ℝ) * c₂ i) + Q₂ = 0 ∧
  ∀ i, electrochemicalPotential R T (z i : ℝ) F (μ₀ i) (c₁ i) φ₁ =
    electrochemicalPotential R T (z i : ℝ) F (μ₀ i) (c₂ i) φ₂

/-- **Mass-balanced Gibbs–Donnan equilibrium.** A two-compartment Gibbs–Donnan equilibrium
that additionally satisfies ion mass balance `c₁ i * V₁ + c₂ i * V₂ = M i` for every
permeating species `i`, given fixed compartment volumes `V₁, V₂ > 0` and prescribed total
ion amounts `M i > 0`.

Source: Waniewski, Pietribiasi and Pstras, Scientific Reports 11 (2021), 22150,
"Equilibrium distribution of permeating ions among compartments", Eq. (34). -/
def IsMassBalancedGibbsDonnanEquilibrium (n : ℕ) (z : Fin n → ℤ)
    (c₁ c₂ : Fin n → ℝ) (Q₁ Q₂ : ℝ) (R T F : ℝ) (μ₀ : Fin n → ℝ)
    (φ₁ φ₂ : ℝ) (V₁ V₂ : ℝ) (M : Fin n → ℝ) : Prop :=
  IsGibbsDonnanEquilibrium n z c₁ c₂ Q₁ Q₂ R T F μ₀ φ₁ φ₂ ∧
  0 < V₁ ∧ 0 < V₂ ∧ (∀ i, 0 < M i) ∧
  ∀ i, c₁ i * V₁ + c₂ i * V₂ = M i

/-- **Nernst characterization of mass-balanced Gibbs–Donnan equilibrium** (Waniewski,
Pietribiasi and Pstras 2021, Eqs. (3)–(4) and Eq. (34)). A configuration is a
mass-balanced Gibbs–Donnan equilibrium exactly when both compartments are
bulk-electroneutral, every permeating species satisfies the Nernst relation
`φ₁ - φ₂ = nernstPotential R T zᵢ F (c₁ i) (c₂ i)` (equivalently the Boltzmann ratio
`c₂ i / c₁ i = exp (-zᵢ F Δφ / (R T))` with `Δφ = φ₂ - φ₁`), and ion mass balance holds,
under the model setup conditions. The unrestricted (non-mass-balanced) equilibrium is the
instance `V₁ = V₂ = 1`, `M i = c₁ i + c₂ i`: mass balance then holds by `ring`, positivity
of `M` by `add_pos` from concentration positivity, and projecting the first conjunct
recovers `IsGibbsDonnanEquilibrium`.

Source: J. Waniewski, M. Pietribiasi and L. Pstras, "Calculation of the Gibbs–Donnan
factors for multi-ion solutions with non-permeating charge on both sides of a
permselective membrane", Scientific Reports 11 (2021), 22150,
https://doi.org/10.1038/s41598-021-00899-y, Eqs. (1)–(4) and Eq. (34). -/
public theorem_wanted gibbs_donnan_equilibrium_iff_nernst (n : ℕ) (z : Fin n → ℤ)
    (c₁ c₂ : Fin n → ℝ) (Q₁ Q₂ : ℝ) (R T F : ℝ) (μ₀ : Fin n → ℝ)
    (φ₁ φ₂ : ℝ) (V₁ V₂ : ℝ) (M : Fin n → ℝ) :
    IsMassBalancedGibbsDonnanEquilibrium n z c₁ c₂ Q₁ Q₂ R T F μ₀ φ₁ φ₂ V₁ V₂ M ↔
      (GibbsDonnanSetup n z c₁ c₂ R T F ∧
      (∑ i, (z i : ℝ) * c₁ i) + Q₁ = 0 ∧
      (∑ i, (z i : ℝ) * c₂ i) + Q₂ = 0 ∧
      (∀ i, φ₁ - φ₂ = nernstPotential R T (z i : ℝ) F (c₁ i) (c₂ i)) ∧
      0 < V₁ ∧ 0 < V₂ ∧ (∀ i, 0 < M i) ∧
      ∀ i, c₁ i * V₁ + c₂ i * V₂ = M i)

end WantedExt.Biology.GibbsDonnanWanted
