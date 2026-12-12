/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Domains.Chemistry.ElectronicStructure.ElectronicStructureModels

/-! # Lieb–Simon asymptotic exactness theorem for Thomas–Fermi theory -/

@[expose] public section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure

open Filter Topology

/-- Lieb–Simon asymptotic exactness of Thomas–Fermi theory. Hartree atomic units (kinetic
energy `-½ Δ`), `q ≥ 1` spin states, `γ_q = (3/10)(6π²/q)^{2/3}`. Fix `K ≥ 1` nuclei with
charges `zₖ > 0` at distinct `rₖ`, and `λ > 0`. For `Z > 0` put `Zₖ = zₖ Z` and
`Rₖ = Z^{-1/3} rₖ`, and let `N(Z)` be positive integers with `N(Z) / Z → λ`. Then
`E^TF(λZ; zₖZ, Z^{-1/3}rₖ) = Z^{7/3} E^TF(λ; zₖ, rₖ)` for every `Z > 0`, and
`E^Q_{N(Z)}(zₖZ, Z^{-1/3}rₖ) / Z^{7/3} → E^TF(λ; zₖ, rₖ)` as `Z → ∞`. Here `E^TF(λ; ·)` is the
infimum of the Thomas–Fermi functional (nuclear repulsion included) over `ρ ≥ 0` with
`∫ ρ ≤ λ`, and `E^Q_N` is the clamped-nuclei ground-state energy with nuclear repulsion. For
molecules the limit may be positive at small separations; negativity is claimed only for atoms
(`thomasFermiEnergy_atom_neg`).

Sources: E. H. Lieb and B. Simon, *The Thomas-Fermi theory of atoms, molecules and solids*,
Advances in Mathematics 23 (1977), no. 1, 22–116,
https://doi.org/10.1016/0001-8708(77)90108-6. -/
public theorem_wanted lieb_simon_asymptotic_exactness (q : ℕ) (hq : 1 ≤ q) (K : ℕ)
    (hK : 1 ≤ K) (z : Fin K → ℝ) (hz : ∀ k, 0 < z k) (r : Fin K → Position)
    (hr : Function.Injective r) (lam : ℝ) (hlam : 0 < lam) (N : ℝ → ℕ)
    (hNpos : ∀ Z, 0 < N Z) (hN : Tendsto (fun Z : ℝ => (N Z : ℝ) / Z) atTop (𝓝 lam)) :
    (∀ Z : ℝ, 0 < Z →
      thomasFermiEnergy q (fun k => z k * Z) (fun k => Z ^ (-(1 / 3 : ℝ)) • r k) (lam * Z) =
        Z ^ (7 / 3 : ℝ) * thomasFermiEnergy q z r lam) ∧
    Tendsto (fun Z : ℝ =>
        clampedNucleiEnergy q (N Z) (fun k => z k * Z) (fun k => Z ^ (-(1 / 3 : ℝ)) • r k) /
          Z ^ (7 / 3 : ℝ))
      atTop (𝓝 (thomasFermiEnergy q z r lam))

/-- For a single nucleus (`K = 1`) of charge `z > 0` at the origin and any `λ > 0`, the
Thomas–Fermi energy `E^TF(λ; z, 0)` is strictly negative, so the Lieb–Simon limit is a
nontrivial ratio for atoms. No sign is claimed for molecules.

Sources: E. H. Lieb and B. Simon, *The Thomas-Fermi theory of atoms, molecules and solids*,
Advances in Mathematics 23 (1977), no. 1, 22–116,
https://doi.org/10.1016/0001-8708(77)90108-6. -/
public theorem_wanted thomasFermiEnergy_atom_neg (q : ℕ) (hq : 1 ≤ q) (z : ℝ) (hz : 0 < z)
    (lam : ℝ) (hlam : 0 < lam) :
    thomasFermiEnergy q (fun _ : Fin 1 => z) (fun _ => 0) lam < 0

/-- The neutral-atom case of the Lieb–Simon theorem: `E^Q(Z) = -c_TF Z^{7/3} + o(Z^{7/3})` for
integer `Z → ∞`, `N = Z`, with `c_TF = -E^TF(1; 1, 0)`; that is,
`E^Q_Z(Z, 0) / Z^{7/3} → E^TF(1; 1, 0)`.

Sources: E. H. Lieb and B. Simon, *The Thomas-Fermi theory of atoms, molecules and solids*,
Advances in Mathematics 23 (1977), no. 1, 22–116,
https://doi.org/10.1016/0001-8708(77)90108-6. -/
public theorem_wanted lieb_simon_neutral_atom (q : ℕ) (hq : 1 ≤ q) :
    Tendsto (fun Z : ℕ =>
        clampedNucleiEnergy q Z (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) / (Z : ℝ) ^ (7 / 3 : ℝ))
      atTop (𝓝 (thomasFermiEnergy q (fun _ : Fin 1 => 1) (fun _ => 0) 1))

end WantedExt.Chemistry.ElectronicStructure
