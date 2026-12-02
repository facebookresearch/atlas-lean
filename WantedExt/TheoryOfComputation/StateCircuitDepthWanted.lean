/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Circuit depth of a quantum state and trivial states — wishlist
This file records the circuit depth of a quantum state as a `def_wanted` declaration.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

open scoped ComplexOrder

namespace MathlibExt.TheoryOfComputation.StateCircuitDepthWanted

set_option autoImplicit false

/-- The circuit depth of an `n`-qubit state `ρ`: `ρ` ranges over density matrices
on `n` qubits, that is, complex `2 ^ n × 2 ^ n` matrices that are positive
semidefinite of trace one. The depth is the least `d` such that
`ρ = Tr_anc (U (|0⟩⟨0|^{⊗(n+a)}) U†)` for some number `a` of ancilla qubits
and some circuit `U` of depth `d` consisting of arbitrary two-qubit gates, with
no geometric locality assumed. A family of `n`-qubit states is trivial when its
circuit depth is bounded by a constant independent of `n`.

Sources: Anurag Anshu, Nikolas P. Breuckmann, Chinmay Nirkhe, "NLTS Hamiltonians
from good quantum codes", STOC (2023); arXiv:2206.13228. Michael H. Freedman,
Matthew B. Hastings, "Quantum systems on non-k-hyperfinite complexes: a
generalization of classical statistical mechanics on expander graphs", Quantum
Information and Computation 14 (2014); arXiv:1301.1363. -/
public def_wanted stateCircuitDepth (n : ℕ) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hρ : ρ.PosSemidef ∧ ρ.trace = 1) : ℕ

end MathlibExt.TheoryOfComputation.StateCircuitDepthWanted
