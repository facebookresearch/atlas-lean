/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.QuantumIsingJordanWigner
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Exact energy spectrum of the two-site quantum Ising chain

## i. Overview

The periodic two-site transverse-field Ising Hamiltonian retains both directed
bonds, so the coupling is `-2 J X₀ X₁`. Its computational basis has an even
parity block and an odd parity block. This module uses the actual spin matrices
from `QuantumIsingJordanWigner`.

## ii. Main results

This initial draft defines the physical parity blocks and the energy radius.
The basis permutation, characteristic polynomial and exact spectrum are being proved.

## iii. Table of contents

* A. Finite parity blocks and their energy scale.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§1, (16)–(20), pp. 8–9; §2, (23)–(33), pp. 9–11)][mbeng2024quantumIsing].
The two-site calculation is an explicit finite specialization of that Hamiltonian.
-/

@[expose] public section

namespace PhyslibExt.CondensedMatter.QuantumIsingSpectrum

/-- The even-parity block in the ordered computational states `00`, `11`. -/
def evenBlock (J h : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-2 * (h : ℂ), -2 * (J : ℂ); -2 * (J : ℂ), 2 * (h : ℂ)]

/-- The odd-parity block in the ordered computational states `10`, `01`. -/
def oddBlock (J : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -2 * (J : ℂ); -2 * (J : ℂ), 0]

/-- The radius entering the two even-parity energies. -/
noncomputable def energyRadius (J h : ℝ) : ℝ := Real.sqrt (J ^ 2 + h ^ 2)

end PhyslibExt.CondensedMatter.QuantumIsingSpectrum
