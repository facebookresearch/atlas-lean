/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.ElectronicStructure.ElectronicStructureModels

/-! # Solovej's asymptotic neutrality theorem for Hartree–Fock atoms -/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure

/-- The Hartree–Fock energy `E^HF(N, Z)` of `N` electrons (`q = 2`) around one nucleus of charge
`Z` at the origin (`V = Z/|x|`, `U = 0`); `E^HF(0, Z) = 0`. -/
def atomicHartreeFockEnergy (N : ℕ) (Z : ℝ) : ℝ :=
  hartreeFockEnergy 2 N (fun _ : Fin 1 => Z) (fun _ => 0)

/-- `(N, Z)` binds in Hartree–Fock theory: the infimum `E^HF(N, Z)` is attained. -/
def HartreeFockBinds (N : ℕ) (Z : ℝ) : Prop :=
  ∃ φ G, IsHartreeFockMinimizer 2 N (fun _ : Fin 1 => Z) (fun _ => 0) φ G

/-- Solovej's ionization theorem for Hartree–Fock atoms. Hartree atomic units (kinetic energy
`-½ Δ`), `q = 2`. There is a universal constant `C > 0` such that for all `Z > 0` and `N ≥ 1`:
1. if `(N, Z)` binds, then `N ≤ Z + C`;
2. if `(N, Z)` binds and `N ≥ Z`, then the ionization energy satisfies
   `0 ≤ E^HF(N - 1, Z) - E^HF(N, Z) ≤ C`.

Sources: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of
Mathematics 158 (2003), no. 2, 509–576, https://doi.org/10.4007/annals.2003.158.509. -/
public theorem_wanted solovej_hartree_fock_ionization :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 0 < Z → ∀ N : ℕ, 1 ≤ N → HartreeFockBinds N Z →
      (N : ℝ) ≤ Z + C ∧
      (Z ≤ N → 0 ≤ atomicHartreeFockEnergy (N - 1) Z - atomicHartreeFockEnergy N Z ∧
        atomicHartreeFockEnergy (N - 1) Z - atomicHartreeFockEnergy N Z ≤ C)

end WantedExt.Chemistry.ElectronicStructure
