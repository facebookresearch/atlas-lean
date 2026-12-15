/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.QuantumIsingJordanWigner
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Fourier fermions of the quantum Ising chain

## i. Overview

The site operators are the actual Jordan–Wigner matrices on the computational
basis of `N` qubits. A unit-circle twist multiplies the site operator before
Mathlib's discrete Fourier transform. The periodic twist is `1`; the
antiperiodic twist is `exp(i π / N)`. Sites are numbered from zero.

The factor `1 / sqrt(N)` fixes the normalization of the Fourier operators.
Both boundary conditions use the same `ZMod N` momentum labels, with the
antiperiodic twist shifting the physical momenta by `π / N`.

## ii. Main definitions

* `fourierAnnihilation`: the normalized Fourier transform of the site fermions.
* `fourierCreation`: the adjoint Fourier creation operator.
* `inverseFourier`: the normalized inverse transform, including the site twist.
* `boundaryTwist`: periodic for odd parity, antiperiodic for even parity.

## iii. Table of contents

* A. Twisted Fourier operators on the finite-qubit Hilbert space.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (34)–(47), pp. 12–13)][mbeng2024quantumIsing].
-/

@[expose] public section

open scoped BigOperators

namespace PhyslibExt.CondensedMatter.QuantumIsingFourier

open QuantumIsingJordanWigner

/-! ## A. Twisted Fourier operators on the finite-qubit Hilbert space -/

variable {N : ℕ} [NeZero N]

/-- The site annihilation operator, with the same sites labelled by `ZMod N`. -/
noncomputable def siteAnnihilation (j : ZMod N) : Operator N :=
  annihilation ((ZMod.finEquiv N).symm j)

/-- The site creation operator with cyclic site labels. -/
noncomputable def siteCreation (j : ZMod N) : Operator N :=
  creation ((ZMod.finEquiv N).symm j)

/-- The boundary twist: odd parity is periodic and even parity is antiperiodic.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (37)–(40), pp. 12–13)][mbeng2024quantumIsing]. -/
noncomputable def boundaryTwist (N : ℕ) (odd : Bool) : Circle :=
  if odd then 1 else Circle.exp (Real.pi / N)

/-- The normalized Fourier annihilation matrix, with an arbitrary unit-circle twist.

The twist at site `j` is `q^(-j)` and the character is `exp(-2πi j k / N)`.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (38), p. 12)][mbeng2024quantumIsing]. -/
noncomputable def fourierAnnihilation (q : Circle) (k : ZMod N) : Operator N :=
  (Real.sqrt N : ℂ)⁻¹ •
    ZMod.dft (fun j : ZMod N => (q : ℂ)⁻¹ ^ j.val • siteAnnihilation j) k

/-- The actual adjoint of the Fourier annihilation matrix. -/
noncomputable def fourierCreation (q : Circle) (k : ZMod N) : Operator N :=
  (fourierAnnihilation q k).conjTranspose

/-- The inverse Fourier transform of a family of momentum-space operators.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (38), p. 12)][mbeng2024quantumIsing]. -/
noncomputable def inverseFourier (q : Circle) (Ψ : ZMod N → Operator N)
    (j : ZMod N) : Operator N :=
  (q : ℂ) ^ j.val • ((Real.sqrt N : ℂ) • (ZMod.dft.symm Ψ j))

end PhyslibExt.CondensedMatter.QuantumIsingFourier
