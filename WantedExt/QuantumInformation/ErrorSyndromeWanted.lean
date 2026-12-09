/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.PauliGroup
public import CSLibExt.TheoryOfComputation.StabilizerGroup

@[expose] public section

namespace WantedExt.QuantumInformation.ErrorSyndromeWanted

open Cslib.CodingTheory
open Cslib.StabilizerGroupWanted
open scoped Matrix

/-- **Error syndrome of a stabilizer code.** Let `S` be a stabilizer group on `n` qubits,
with `k ≤ n` and an ordered family `M` of `n - k` generators in `S` whose binary vectors
are linearly independent over `ZMod 2`. For `E : PauliGroup n`, its error syndrome is the
vector `f : Fin (n - k) → ZMod 2` defined by `f j = 0` exactly when the matrices of `E`
and `M j` commute, and `f j = 1` exactly when they anticommute:
`E.toMatrix * (M j).toMatrix = -((M j).toMatrix * E.toMatrix)`.
Each coordinate equals the symplectic product
`f j = PauliGroup.symplecticForm n E.vec (M j).vec`. For every code vector
`ψ : (Fin n → ZMod 2) → ℂ` fixed by all generators, the corrupted vector satisfies
`(M j).toMatrix *ᵥ (E.toMatrix *ᵥ ψ) = ((-1 : ℂ) ^ (f j).val) • (E.toMatrix *ᵥ ψ)`.
For a normalized code state, this eigenvector identity gives the generator measurement
outcomes `(-1) ^ (f j).val` with certainty. Generator indices start at zero; their order
determines the coordinates of `f`.

Sources: D. Gottesman, *An introduction to quantum error correction and fault-tolerant
quantum computation*, Proceedings of Symposia in Applied Mathematics 68 (2010),
arXiv:0904.2557, Section 2.3; D. Gottesman, *Stabilizer codes and quantum error correction*,
PhD thesis, California Institute of Technology (1997), arXiv:quant-ph/9705052,
Section 3.2, equation (3.9); J. Preskill, *Lecture Notes for Physics 229: Quantum Information
and Computation*, Chapter 7 (Caltech, 1998), Sections 7.9.1–7.9.2,
equations (7.123) and (7.135). -/
def_wanted errorSyndrome {n k : ℕ} (hk : k ≤ n)
    (S : Subgroup (PauliGroup n)) (hS : IsStabilizerGroup S)
    (M : Fin (n - k) → PauliGroup n) (hmem : ∀ j, M j ∈ S)
    (hind : LinearIndependent (ZMod 2) fun j => (M j).vec)
    (hgen : S = Subgroup.closure (Set.range M)) (E : PauliGroup n) :
    {f : Fin (n - k) → ZMod 2 // ∀ j,
      (f j = 0 ↔ Commute E.toMatrix (M j).toMatrix) ∧
      (f j = 1 ↔ E.toMatrix * (M j).toMatrix = -((M j).toMatrix * E.toMatrix)) ∧
      f j = PauliGroup.symplecticForm n E.vec (M j).vec ∧
      ∀ ψ : (Fin n → ZMod 2) → ℂ, (∀ i, (M i).toMatrix *ᵥ ψ = ψ) →
        (M j).toMatrix *ᵥ (E.toMatrix *ᵥ ψ) =
          ((-1 : ℂ) ^ (f j).val) • (E.toMatrix *ᵥ ψ)}

end WantedExt.QuantumInformation.ErrorSyndromeWanted
