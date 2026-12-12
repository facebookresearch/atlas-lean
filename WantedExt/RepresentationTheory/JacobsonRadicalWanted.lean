/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section

universe u v

namespace WantedExt.RepresentationTheory.JacobsonRadical

/-- **The radical consists of the elements annihilating every simple module.**
Let `A` be a ring with identity and `a : A`. Then `a` belongs to every maximal left
ideal of `A` if and only if `a • x = 0` for every simple left `A`-module `S` and
every `x : S`. Thus membership in the Jacobson radical is expressed as membership
in the intersection of the maximal left ideals, as in
`Ring.jacobson_eq_sInf_isMaximal`.
The module carriers range over `Type (max u v)`, where `A : Type u` and `v` is arbitrary.

Source: Peter Webb, *A Course in Finite Group Representation Theory*, author's
prepublication version of 23 February 2016, §6.3, Proposition 6.3.2(1), p. 91,
https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf. -/
public theorem_wanted mem_jacobson_iff_forall_smul_eq_zero
    (A : Type u) [Ring A] (a : A) :
    (∀ I : Ideal A, I.IsMaximal → a ∈ I) ↔
      ∀ (S : Type (max u v)) [AddCommGroup S] [Module A S] [IsSimpleModule A S],
        ∀ x : S, a • x = 0

end WantedExt.RepresentationTheory.JacobsonRadical
