/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Quantum.PauliXZ

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Jordan–Wigner transformation of the quantum Ising chain

## i. Overview

The Hilbert space is the actual finite computational basis of `N` qubits. Pauli and
Jordan–Wigner operators are complex matrices on this basis, using the existing XZ
Pauli representation. The bit `0` has spin `Z = +1` and no fermion; the bit `1` has
spin `Z = -1` and one fermion.

For the periodic chain, the interaction is `-J X_j X_(j+1)` and the transverse field
is `-h Z_j`. A chain with `n + 1` sites retains its last-to-first bond, including
the self-bond at `n = 0` and the two directed bonds at `n = 1`.

## ii. Main results

This module develops the actual matrix Jordan–Wigner operators, their canonical
anticommutation relations, the quadratic form of the Ising Hamiltonian and its
even/odd parity boundary term. The even sector has the antiperiodic fermion sign;
the odd sector has the periodic sign. Diagonalization and the energy spectrum are
separate results.

## iii. Table of contents

* A. Computational-basis Pauli and Jordan–Wigner matrices.
* B. Ising Hamiltonians and parity sectors.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§1, (16)–(20), pp. 8–9; §2, (23)–(33), pp. 9–11)][mbeng2024quantumIsing].
-/

@[expose] public section

open scoped BigOperators

namespace PhyslibExt.CondensedMatter.QuantumIsingJordanWigner

open MathlibExt.Quantum.PauliXZ

/-! ## A. Computational-basis Pauli and Jordan–Wigner matrices -/

/-- The computational basis of `N` qubits, also the occupation basis of `N` fermions. -/
abbrev Basis (N : ℕ) := Fin N → ZMod 2

/-- A complex operator on the full `2^N`-dimensional computational basis. -/
abbrev Operator (N : ℕ) := Matrix (Basis N) (Basis N) ℂ

/-- The bit mask of one site. -/
def siteMask {N : ℕ} (j : Fin N) : Basis N := fun k => if k = j then 1 else 0

/-- The parity string on sites strictly before `j`. -/
def prefixMask {N : ℕ} (j : Fin N) : Basis N := fun k => if k < j then 1 else 0

/-- Pauli `X` at site `j`, acting on the full computational basis. -/
noncomputable def spinX {N : ℕ} (j : Fin N) : Operator N := pauliXZ (siteMask j) 0

/-- Pauli `Z` at site `j`; bit `0` has eigenvalue `+1`. -/
noncomputable def spinZ {N : ℕ} (j : Fin N) : Operator N := pauliXZ 0 (siteMask j)

/-- The first Jordan–Wigner Majorana at site `j`, the preceding `Z` string times `X_j`. -/
noncomputable def majoranaX {N : ℕ} (j : Fin N) : Operator N :=
  pauliXZ (siteMask j) (prefixMask j)

/-- The second Jordan–Wigner Majorana at site `j`, the preceding `Z` string times `Y_j`.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§1, (16), p. 8)][mbeng2024quantumIsing]. -/
noncomputable def majoranaY {N : ℕ} (j : Fin N) : Operator N :=
  Complex.I • pauliXZ (siteMask j) (prefixMask j + siteMask j)

/-- The actual annihilation matrix `(a_j + i b_j) / 2` in the occupation basis. -/
noncomputable def annihilation {N : ℕ} (j : Fin N) : Operator N :=
  (1 / 2 : ℂ) • (majoranaX j + Complex.I • majoranaY j)

/-- The actual creation matrix `(a_j - i b_j) / 2` in the occupation basis. -/
noncomputable def creation {N : ℕ} (j : Fin N) : Operator N :=
  (1 / 2 : ℂ) • (majoranaX j - Complex.I • majoranaY j)

/-- The site occupation operator, as the product of creation and annihilation matrices. -/
noncomputable def occupation {N : ℕ} (j : Fin N) : Operator N :=
  creation j * annihilation j

/-- Total fermion parity, diagonal with sign `(-1)` to the total occupation number. -/
noncomputable def parity (N : ℕ) : Operator N := pauliXZ 0 (fun _ => 1)

/-! ## B. Ising Hamiltonians and parity sectors -/

/-- The open transverse-field Ising Hamiltonian on `n + 1` sites. -/
noncomputable def openSpinHamiltonian (n : ℕ) (J h : ℝ) : Operator (n + 1) :=
  -(J : ℂ) • (∑ j : Fin n, spinX j.castSucc * spinX j.succ) -
    (h : ℂ) • (∑ j : Fin (n + 1), spinZ j)

/-- The periodic spin Hamiltonian, retaining the last-to-first bond for every `n`.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§2, (23), p. 9)][mbeng2024quantumIsing]. -/
noncomputable def spinHamiltonian (n : ℕ) (J h : ℝ) : Operator (n + 1) :=
  openSpinHamiltonian n J h - (J : ℂ) • (spinX (Fin.last n) * spinX 0)

/-- The quadratic Majorana Hamiltonian without the last-to-first bond. -/
noncomputable def bulkHamiltonian (n : ℕ) (J h : ℝ) : Operator (n + 1) :=
  Complex.I • ((h : ℂ) • (∑ j : Fin (n + 1), majoranaX j * majoranaY j) +
    (J : ℂ) • (∑ j : Fin n, majoranaY j.castSucc * majoranaX j.succ))

/-- The full periodic spin Hamiltonian in Majorana form, with the parity operator
in the boundary term. -/
noncomputable def fermionHamiltonian (n : ℕ) (J h : ℝ) : Operator (n + 1) :=
  bulkHamiltonian n J h - (Complex.I * (J : ℂ)) •
    (parity (n + 1) * majoranaY (Fin.last n) * majoranaX 0)

/-- The projector onto even (`odd = false`) or odd (`odd = true`) fermion parity.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§2, (28), p. 10)][mbeng2024quantumIsing]. -/
noncomputable def parityProjector (N : ℕ) (odd : Bool) : Operator N :=
  (1 / 2 : ℂ) • (1 + (if odd then (-1 : ℂ) else 1) • parity N)

/-- The quadratic Hamiltonian with a scalar boundary sign: antiperiodic for even
parity, periodic for odd parity. It acts on the full space until projected. -/
noncomputable def sectorHamiltonian (n : ℕ) (J h : ℝ) (odd : Bool) : Operator (n + 1) :=
  bulkHamiltonian n J h +
    (if odd then Complex.I * (J : ℂ) else -(Complex.I * (J : ℂ))) •
      (majoranaY (Fin.last n) * majoranaX 0)

end PhyslibExt.CondensedMatter.QuantumIsingJordanWigner

end
