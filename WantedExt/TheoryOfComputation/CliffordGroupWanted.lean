/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Clifford group on `n` qubits
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.PauliGroup
public import CSLibExt.Coding.CliffordGroup

@[expose] public section

namespace Cslib.CodingTheory.CliffordGroupWanted

open Matrix Cslib.CodingTheory Cslib.CodingTheory.Clifford

/-- **The Clifford group on `n` qubits.** The `n`-qubit Clifford group `𝒞ₙ` is the group of
unitaries `U` on `(ℂ²)^{⊗ n}` that map the Pauli group `𝒫ₙ` to itself under conjugation,
`𝒞ₙ = {U : U 𝒫ₙ U* = 𝒫ₙ}`. It contains every scalar unitary `e^{iθ} I` and the Pauli group
itself, and the projective Clifford group is its quotient by the scalars `U(1)`, in which `U`
and `e^{iθ} U` are identified.

The group is the existing `Cslib.CodingTheory.Clifford.cliffordGroup n`, a subgroup of the
unitaries on the computational basis indexed by `Fin n → ZMod 2`, and the projective group is
`Cslib.CodingTheory.Clifford.ProjectiveClifford n`. This statement checks those declarations
against the page: (1) a unitary `U` lies in `cliffordGroup n` exactly when the set
`{U P U* : P ∈ 𝒫ₙ}` of conjugated Pauli matrices equals the set `𝒫ₙ` of Pauli matrices;
(2) every scalar unitary `z • I` with `|z| = 1` lies in it; (3) every Pauli matrix lies in it;
(4) two Clifford unitaries have the same class in `ProjectiveClifford n` exactly when they
differ by a scalar `z` with `|z| = 1`.

Sources: D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis, California
Institute of Technology (1997), arXiv:quant-ph/9705052, §5.3; D. Gottesman, *An introduction
to quantum error correction and fault-tolerant quantum computation*, Proc. Sympos. Appl. Math.
68 (2010), arXiv:0904.2557, §3.5; R. de Wolf, *Quantum Computing: Lecture Notes*,
arXiv:1907.09415v6, §20.2. -/
public theorem_wanted clifford_group_on_n_qubits (n : ℕ) :
    (∀ U : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ,
      U ∈ cliffordGroup n ↔
        Set.range (fun P : PauliGroup n =>
            (U : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) * P.toMatrix *
              (U : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)ᴴ) =
          Set.range (PauliGroup.toMatrix (n := n))) ∧
    (∀ (z : unitary ℂ) (U : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ),
      (U : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) = (z : ℂ) • 1 → U ∈ cliffordGroup n) ∧
    (∀ P : PauliGroup n, pauliUnitaryHom n P ∈ cliffordGroup n) ∧
    (∀ U V : cliffordGroup n,
      (QuotientGroup.mk U : ProjectiveClifford n) = QuotientGroup.mk V ↔
        ∃ z : unitary ℂ,
          ((U : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) :
              Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) =
            (z : ℂ) • ((V : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) :
              Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ))

end Cslib.CodingTheory.CliffordGroupWanted
