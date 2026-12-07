/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.PauliGroup
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

@[expose] public section

namespace MathlibExt.QuantumInformation.SymplecticGramSchmidtWanted

open Cslib.CodingTheory.PauliGroup

/-- Symplectic Gram–Schmidt over `ZMod 2`: an isotropic subspace `V` of dimension
`n - k` has a symplectic complement of dimension `n + k` containing `V`, with
`k` pairs of vectors `z i`, `x i` spanning a direct complement to `V`. Each
family is isotropic, and the mixed pairings are the Kronecker delta.

The hypothesis `k ≤ n` makes explicit the range of the number of encoded
qubits and prevents truncated natural-number subtraction from admitting
`k > n`. The flipped form in `Vperp` gives the convention
`u ∈ Vperp ↔ ∀ v ∈ V, symplecticForm n u v = 0`. The spanning equality and
`Disjoint V W` express the internal direct sum.

Sources: J. Preskill, *Lecture Notes for Physics 229: Quantum Information and
Computation*, Chapter 7 (1998), Section 7.9.4, equation (7.145),
https://www.preskill.caltech.edu/ph229/notes/chap7.pdf;
D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis
(1997), arXiv:quant-ph/9705052, Section 4.1, equations (4.3)–(4.6). -/
public theorem_wanted symplectic_gram_schmidt (n k : ℕ) (hk : k ≤ n)
    (V : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (hiso : ∀ v ∈ V, ∀ w ∈ V, symplecticForm n v w = 0)
    (hdim : Module.finrank (ZMod 2) V = n - k) :
    let Vperp := (symplecticForm n).flip.orthogonal V
    V ≤ Vperp ∧ Module.finrank (ZMod 2) Vperp = n + k ∧
      ∃ z x : Fin k → (Fin n → ZMod 2) × (Fin n → ZMod 2),
        (∀ i, z i ∈ Vperp) ∧
        (∀ i, x i ∈ Vperp) ∧
        (∀ i j, symplecticForm n (z i) (z j) = 0) ∧
        (∀ i j, symplecticForm n (x i) (x j) = 0) ∧
        (∀ i j, symplecticForm n (z i) (x j) = if i = j then 1 else 0) ∧
        let W := Submodule.span (ZMod 2) (Set.range z ∪ Set.range x)
        Vperp = V ⊔ W ∧ Disjoint V W

end MathlibExt.QuantumInformation.SymplecticGramSchmidtWanted
