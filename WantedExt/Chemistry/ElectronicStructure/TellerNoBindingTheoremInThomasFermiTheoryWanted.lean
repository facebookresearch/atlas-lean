/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.ElectronicStructure.ElectronicStructureModels

/-! # Teller's no-binding theorem in Thomas–Fermi theory -/

@[expose] public section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure

/-- Scaling of the neutral Thomas–Fermi atom: `e(Z) = e(1) Z^{7/3}` for every nuclear charge
`Z > 0` (Hartree atomic units, `q ≥ 1` spin states, constant `γ_q = (3/10)(6π²/q)^{2/3}`).

Sources: E. H. Lieb and B. Simon, *The Thomas-Fermi theory of atoms, molecules and solids*,
Advances in Mathematics 23 (1977), no. 1, 22–116,
https://doi.org/10.1016/0001-8708(77)90108-6. -/
public theorem_wanted atomicTFEnergy_eq_mul_rpow (q : ℕ) (hq : 1 ≤ q) (Z : ℝ) (hZ : 0 < Z) :
    atomicTFEnergy q Z = atomicTFEnergy q 1 * Z ^ (7 / 3 : ℝ)

/-- Teller's no-binding theorem. In Thomas–Fermi theory (Hartree atomic units, kinetic energy
`-½ Δ`, `q ≥ 1` spin states, `γ_q = (3/10)(6π²/q)^{2/3}`), for every `K ≥ 2` nuclei with
charges `Zₖ > 0` at distinct positions `Rₖ`, the neutral molecular energy, nuclear repulsion
`U = ∑_{k<l} Zₖ Zₗ / |Rₖ - Rₗ|` included, strictly exceeds the sum of the neutral atomic
energies: `E^TF(Z₁, …, Z_K; R₁, …, R_K) > ∑ₖ e(Zₖ)`. The neutral energy is the infimum of
`γ_q ∫ ρ^{5/3} - ∫ V ρ + D(ρ, ρ) + U` over `ρ ≥ 0` in `L¹ ∩ L^{5/3}` with `∫ ρ = ∑ₖ Zₖ`.

Sources: E. Teller, *On the Stability of Molecules in the Thomas-Fermi Theory*, Reviews of
Modern Physics 34 (1962), no. 4, 627–631, https://doi.org/10.1103/revmodphys.34.627;
E. H. Lieb and B. Simon, *The Thomas-Fermi theory of atoms, molecules and solids*, Advances in
Mathematics 23 (1977), no. 1, 22–116, https://doi.org/10.1016/0001-8708(77)90108-6. -/
public theorem_wanted teller_no_binding (q : ℕ) (hq : 1 ≤ q) (K : ℕ) (hK : 2 ≤ K)
    (Z : Fin K → ℝ) (hZ : ∀ k, 0 < Z k) (R : Fin K → Position) (hR : Function.Injective R) :
    ∑ k, atomicTFEnergy q (Z k) < neutralTFEnergy q Z R

end WantedExt.Chemistry.ElectronicStructure
