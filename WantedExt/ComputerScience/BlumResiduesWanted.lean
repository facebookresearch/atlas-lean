/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.RSA
public import Mathlib.Data.Nat.Totient
public import WantedExt.ComputerScience.CompositeJacobiWanted

@[expose] public section

namespace Cslib.Crypto.PublicKey.CompositeJacobi

open Cslib.Crypto.PublicKey

local instance (key : RSA.Key) : NeZero key.n := ⟨Nat.ne_of_gt key.n_pos⟩

/-- **Squaring permutes the quadratic residues modulo a Blum integer.** Let `N = p q` be the
modulus of an RSA key whose prime factors are both `3` modulo `4`. Every quadratic residue
`y` modulo `N` has exactly four square roots among the units (every square root of a unit
is a unit), exactly one of which is itself a quadratic residue; hence squaring is a
permutation of `QR_N`. Moreover `-1` is a pseudosquare (a Jacobi-positive non-residue), so
`QR_N` and the pseudosquares both have cardinality `φ(N) / 4`.

Sources: J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd edition, CRC
Press, 2020; O. Goldreich, *Foundations of Cryptography, Volume 1: Basic Tools*, Cambridge
University Press, 2001. -/
theorem_wanted blumResidues :
  ∀ (key : RSA.Key), IsBlum key →
    (∀ y ∈ quadraticResidues key.n,
      (Finset.univ.filter (fun x : (ZMod key.n)ˣ => x ^ 2 = y)).card = 4 ∧
      (Finset.univ.filter (fun x : (ZMod key.n)ˣ => x ^ 2 = y ∧ x ∈ quadraticResidues key.n)).card =
        1) ∧
    (∃ σ : Equiv.Perm ↥(quadraticResidues key.n),
      ∀ x : ↥(quadraticResidues key.n), (σ x : (ZMod key.n)ˣ) = (x : (ZMod key.n)ˣ) ^ 2) ∧
    (-1 : (ZMod key.n)ˣ) ∈ pseudosquares key.n ∧
    (quadraticResidues key.n).card = (pseudosquares key.n).card ∧
    (quadraticResidues key.n).card = Nat.totient key.n / 4

end Cslib.Crypto.PublicKey.CompositeJacobi
