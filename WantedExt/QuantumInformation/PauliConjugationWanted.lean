/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.CSSCode
public import CSLibExt.Coding.CliffordGroup
public import CSLibExt.QuantumInformation.PauliExpansion
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

open scoped Matrix
open Cslib.CodingTheory
open Cslib.CodingTheory.CSS Cslib.CodingTheory.Clifford

namespace MathlibExt.QuantumInformation.PauliConjugationWanted

local notation "MQ" n => Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ
local notation "UQ" n => Matrix.unitaryGroup (Fin n → ZMod 2) ℂ

/-- A unitary is determined up to global phase by its conjugation action on
all Pauli operators `X^a Z^b`. For Clifford operators, the images of the
single-qubit generators `X_j` and `Z_j` suffice. The unitaries fixing every
Pauli group element by conjugation are exactly the scalar phases.

Conjugated images are equal as matrices, and the global phase is
`exp (i θ)` for an arbitrary real angle. The computational basis is indexed
by binary strings, including the unique empty string when `n = 0`.

Sources: D. Gottesman, An introduction to quantum error correction and
fault-tolerant quantum computation, Proc. Sympos. Appl. Math. 68 (2010),
arXiv:0904.2557, Section 3.5; J. Preskill, Lecture Notes for Physics 229:
Quantum Information and Computation, Chapter 7 (1998), Section 7.2,
equation (7.12). -/
public theorem_wanted unitary_determined_up_to_phase (n : ℕ) :
    (∀ (U V : UQ n)
      (hPauli : ∀ a b : Fin n → ZMod 2,
        (U : MQ n) * pauli a b * (U : MQ n)ᴴ =
          (V : MQ n) * pauli a b * (V : MQ n)ᴴ),
      ∃ θ : ℝ, (U : MQ n) = Complex.exp (Complex.I * (θ : ℂ)) • (V : MQ n)) ∧
    (∀ (U V : UQ n) (hU : U ∈ cliffordGroup n) (hV : V ∈ cliffordGroup n)
      (hGenerators : ∀ j : Fin n,
        (U : MQ n) * pauli (Pi.single j 1) 0 * (U : MQ n)ᴴ =
          (V : MQ n) * pauli (Pi.single j 1) 0 * (V : MQ n)ᴴ ∧
        (U : MQ n) * pauli 0 (Pi.single j 1) * (U : MQ n)ᴴ =
          (V : MQ n) * pauli 0 (Pi.single j 1) * (V : MQ n)ᴴ),
      ∃ θ : ℝ, (U : MQ n) = Complex.exp (Complex.I * (θ : ℂ)) • (V : MQ n)) ∧
    (∀ U : UQ n,
      (∀ P : PauliGroup n, (U : MQ n) * P.toMatrix * (U : MQ n)ᴴ = P.toMatrix) ↔
        ∃ θ : ℝ, (U : MQ n) = Complex.exp (Complex.I * (θ : ℂ)) • (1 : MQ n))

end MathlibExt.QuantumInformation.PauliConjugationWanted
