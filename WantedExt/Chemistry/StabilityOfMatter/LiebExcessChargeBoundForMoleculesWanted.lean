/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.StabilityOfMatter.CoulombHamiltonian

/-! # Lieb's excess-charge bound `N < 2Z + K` -/

@[expose] public section

namespace WantedExt.Chemistry.StabilityOfMatter

open Domains.Chemistry.StabilityOfMatter

/-- **Lieb's bound.** Hartree units; `K ≥ 1` nuclei with real charges `Zₖ > 0` at distinct `Rₖ`,
`Z = ∑ₖ Zₖ`, `q ≥ 1`; `H_N` the clamped-nuclei Hamiltonian on the full distinguishable space or
on the bosonic or fermionic symmetry subspace (the three `ParticleStatistics` cases),
`E_N = inf spec H_N` there. If `E_N` is an eigenvalue
then `N < 2Z + K`; so for `N ≥ 2Z + K` there is no ground state.

Sources: E. H. Lieb, Bound on the maximum negative ionization of atoms and molecules, Phys. Rev.
A 29 (1984), 3018–3028, https://doi.org/10.1103/physreva.29.3018; E. H. Lieb and R. Seiringer,
The Stability of Matter in Quantum Mechanics, Cambridge University Press, 2009,
https://doi.org/10.1017/cbo9780511819681. -/
public theorem_wanted lieb_excessChargeBound :
    ∀ (stat : ParticleStatistics) (N q K : ℕ) (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ) (EN : ℝ),
      1 ≤ N → 1 ≤ q → 1 ≤ K → (∀ k, 0 < Z k) → Function.Injective R →
      IsElectronicGroundEnergy stat N q Z R EN →
      (∃ f : WaveSpace N q, IsEigenpair (electronicAdmissible stat) (electronicAction Z R) f EN) →
      (N : ℝ) < 2 * ∑ k, Z k + K

end WantedExt.Chemistry.StabilityOfMatter
