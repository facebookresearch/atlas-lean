/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.ElectronicStructure.ThomasFermi

/-! # Teller's no-binding theorem in Thomas–Fermi theory -/

@[expose] public section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure

/-- Scaling of the neutral Thomas–Fermi atom: for $q \ge 1$ spin states and every nuclear charge
$Z > 0$, the neutral atomic Thomas–Fermi energy satisfies $e(Z) = e(1)\,Z^{7/3}$. Here an
infimum of a set of reals that is empty or not bounded below, an integral of a function that is
not integrable, and a quotient by $0$ are $0$, and $Z^{7/3}$ is a real power.

Source: J. P. Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics
158 (2003), 509–576, §1, Remark 1.3, Eqs. (8)–(9), the case $q = 2$;
https://doi.org/10.4007/annals.2003.158.509. The source does not state the case $q \neq 2$. -/
public theorem_wanted atomicTFEnergy_eq_mul_rpow (q : ℕ) (hq : 1 ≤ q) (Z : ℝ) (hZ : 0 < Z) :
    atomicTFEnergy q Z = atomicTFEnergy q 1 * Z ^ (7 / 3 : ℝ)

/-- Teller's no-binding theorem. For $q \ge 1$ spin states and $K \ge 2$ nuclei with charges
$Z_k > 0$ at distinct positions $R_k$, the neutral Thomas–Fermi energy of the molecule, nuclear
repulsion included, is larger than the sum of the neutral atomic energies:
$\sum_k e(Z_k) < E^{\mathrm{TF}}(Z_1, \dots, Z_K; R_1, \dots, R_K)$. Here an infimum of a set
of reals that is empty or not bounded below, an integral of a function that is not integrable,
and a quotient by $0$ are $0$.

Source: E. H. Lieb and B. Simon, *The Thomas-Fermi theory of atoms, molecules and solids*,
Advances in Mathematics 23 (1977), 22–116, as cited in J. P. Solovej, *The ionization conjecture
in Hartree–Fock theory*, Annals of Mathematics 158 (2003), 509–576, §1, the sentence on Teller's
no-binding theorem, reference [17] (not read; unverified). -/
public theorem_wanted teller_no_binding (q : ℕ) (hq : 1 ≤ q) (K : ℕ) (hK : 2 ≤ K)
    (Z : Fin K → ℝ) (hZ : ∀ k, 0 < Z k) (R : Fin K → PhysicalSpace) (hR : Function.Injective R) :
    ∑ k, atomicTFEnergy q (Z k) < neutralTFEnergy q Z R

end WantedExt.Chemistry.ElectronicStructure
