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
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# The normalizer of a stabilizer group is its centralizer

For a stabilizer group `S` — an abelian subgroup of the `n`-qubit Pauli group with
`-I ∉ S` — a Pauli element normalizes `S` exactly when it commutes with every element
of `S`. Hence the normalizer `N(S)` equals the centralizer of `S`, and contains `S`
as a normal subgroup.
-/

@[expose] public section

namespace Cslib.StabilizerNormalizerWanted

open Cslib.CodingTheory
open Cslib.StabilizerGroupWanted

/-- **The normalizer of a stabilizer group is its centralizer.** Let `S` be a stabilizer
group: an abelian subgroup of the `n`-qubit Pauli group `PauliGroup n` with `-I ∉ S`
(`IsStabilizerGroup`). Then an element `A` lies in the normalizer of `S`
(`Subgroup.normalizer`, i.e. `A S A⁻¹ = S`) exactly when it commutes with every element
of `S`; hence the normalizer equals the centralizer (`Subgroup.centralizer`) of `S`,
and `S` sits inside it as a normal subgroup.

Sources: D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis,
California Institute of Technology (1997), arXiv:quant-ph/9705052, Section 3.2,
equation (3.6); D. Gottesman, *An introduction to quantum error correction and
fault-tolerant quantum computation*, Proceedings of Symposia in Applied Mathematics 68
(2010), arXiv:0904.2557, Section 2.3, the paragraph before Theorem 5; J. Preskill,
*Lecture Notes for Physics 229: Quantum Information and Computation*, Chapter 7
"Quantum Error Correction", Section 7.9.2 (the normalizer (or centralizer) group `N(S)`).
-/
theorem_wanted stabilizer_normalizer_eq_centralizer {n : ℕ} (S : Subgroup (PauliGroup n))
    (hS : IsStabilizerGroup S) :
    (∀ A : PauliGroup n, A ∈ Subgroup.normalizer (S : Set (PauliGroup n)) ↔
        ∀ M ∈ S, Commute A M)
      ∧ Subgroup.normalizer (S : Set (PauliGroup n)) =
        Subgroup.centralizer (S : Set (PauliGroup n))
      ∧ S ≤ Subgroup.normalizer (S : Set (PauliGroup n))
      ∧ (S.subgroupOf (Subgroup.normalizer (S : Set (PauliGroup n)))).Normal

end Cslib.StabilizerNormalizerWanted
