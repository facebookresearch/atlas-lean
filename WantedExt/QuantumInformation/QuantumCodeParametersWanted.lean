/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.QuantumCodeDistance
public import CSLibExt.Coding.QuantumSingleton
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

open scoped Matrix
open Matrix Cslib.CodingTheory.CSS Cslib.CodingTheory.QuantumCode

namespace Cslib.CodingTheory.QuantumCodeParametersWanted

/-- An `[[n, k, d]]` quantum code is a complex subspace of the `n`-qubit computational-basis
amplitudes, of dimension `2 ^ k`, whose orthogonal projector has Pauli distance exactly `d`.
The parameters are positive; the separate single-state convention for `k = 0` is excluded.
Source: J. Preskill, *Lecture Notes for Physics 229*, Chapter 7, Section 7.3.1, equation (7.34)
(Caltech, 1998), https://www.preskill.caltech.edu/ph229/notes/chap7.pdf;
D. Gottesman, *Stabilizer Codes and Quantum Error Correction* (1997), Sections 2.3 and 3.2,
https://arxiv.org/abs/quant-ph/9705052. -/
def IsNKDQuantumCode (n k d : ℕ) (Q : Submodule ℂ ((Fin n → ZMod 2) → ℂ)) : Prop :=
  1 ≤ n ∧ 1 ≤ k ∧ 1 ≤ d ∧ Module.finrank ℂ Q = 2 ^ k ∧
    ∃ P : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ,
      Pᴴ = P ∧ P * P = P ∧ LinearMap.range (Matrix.toLin' P) = Q ∧
        HasDistanceAtLeast P d ∧ ¬ HasDistanceAtLeast P (d + 1)

/-- Characterization of an `[[n, k, d]]` quantum code through its orthogonal projector, plus
existence of the exact distance: for every `n`-qubit subspace `Q` of dimension `2 ^ k` with
`1 ≤ k` and orthogonal projector `P`, every Pauli operator of weight less than `d` compresses
to a scalar multiple of `P`, some Pauli operator of weight exactly `d` does not, and such a `d`
exists with `d ≤ n`. Thus `d` is the minimum undetectable Pauli weight, and `k` counts encoded
qubits. The bound `d ≤ n` is the quantum Singleton bound; the `k = 0` single-state convention
is excluded.
Source: J. Preskill, *Lecture Notes for Physics 229*, Chapter 7, Section 7.3.1, equation (7.34),
and Section 7.8.3, equation (7.103) (Caltech, 1998),
https://www.preskill.caltech.edu/ph229/notes/chap7.pdf;
D. Gottesman, *An Introduction to Quantum Error Correction and Fault-Tolerant Quantum
Computation* (2010), Section 2.2, https://arxiv.org/abs/0904.2557. -/
theorem_wanted isNKDQuantumCode_iff (n k : ℕ)
    (Q : Submodule ℂ ((Fin n → ZMod 2) → ℂ))
    (P : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)
    (hP : Pᴴ = P) (hPP : P * P = P) (hQ : LinearMap.range (Matrix.toLin' P) = Q)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hdim : Module.finrank ℂ Q = 2 ^ k) :
    (∀ d : ℕ, IsNKDQuantumCode n k d Q ↔
      1 ≤ d ∧
        (∀ a b : Fin n → ZMod 2,
          pauliWeight a b < d → ∃ c : ℂ, P * pauli a b * P = c • P) ∧
        (∃ a b : Fin n → ZMod 2,
          pauliWeight a b = d ∧ ∀ c : ℂ, P * pauli a b * P ≠ c • P) ∧
        d ≤ n) ∧
    ∃ d : ℕ, IsNKDQuantumCode n k d Q

end Cslib.CodingTheory.QuantumCodeParametersWanted
