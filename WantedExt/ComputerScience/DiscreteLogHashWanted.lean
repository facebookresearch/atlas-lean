/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.HashFunction
public import CSLibExt.Crypto.Hash.DiscreteLogHash
public import CSLibExt.Crypto.PublicKey.Assumptions
public import Cslib.Probability.PMF
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Collision-resistant hashing from the discrete logarithm

In a commutative group `G` of prime order `q` with generator `g`, the discrete-logarithm hash
family `hashFamily q g` draws its key `h = g ^ α` for a uniform `α ∈ ZMod q` and maps
`(a, b) ∈ ZMod q × ZMod q` to `H_h(a, b) = g ^ a * h ^ b`. Every collision
`(a, b) ≠ (a', b')` of `H_{g ^ α}` has `b' - b ≠ 0` and `α = (a - a') / (b' - b)`, so a
collision finder with uniform coins has collision advantage at most the discrete-logarithm
advantage of `solver A`, which runs `A` once and outputs `(a - a') / (b' - b)` (Pedersen's
`extract`) for the finder's output `((a, b), (a', b'))`.

As in `Assumptions.dlogGame`, algorithms are deterministic functions of uniform coins in a
finite nonempty type. This is the prime-order-generator case of the general bound
`collAdvantage_le_dlogGame`, phrased with the Assumptions `dlogAdvantage`; the asymptotic
`CollisionResistant` form is `collisionResistant_of_dlog`.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Section 10.6.1 (Fact 10.3 and Theorem 10.4).
* T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret Sharing*,
  Advances in Cryptology (CRYPTO 1991), LNCS 576, 1992.
-/

@[expose] public section

namespace Cslib.Crypto.DiscreteLogHash

open Cslib.Crypto.Framework Cslib.Crypto.PublicKey.Assumptions
open Cslib.Crypto.PublicKey (gpow)
open Cslib.Probability.PMF (uniformOfFintype)

/-- **Collision-resistant hashing from the discrete logarithm.** In a commutative group `G` of
prime order `q` with generator `g`, the discrete-logarithm hash family `hashFamily q g` (key
`h = g ^ α` for uniform `α ∈ ZMod q`, hash `H_h(a, b) = g ^ a * h ^ b`) satisfies: every
collision `(a, b) ≠ (a', b')` of `H_{g ^ α}` has `b' - b ≠ 0` and
`α = (a - a') / (b' - b)`; and every collision finder `A` with uniform coins has collision
advantage at most the discrete-logarithm advantage of `solver A`, which runs `A` once and
outputs `(a - a') / (b' - b)` for `A`'s output `((a, b), (a', b'))`.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Section 10.6.1, Fact 10.3 and Theorem 10.4; T. P. Pedersen, *Non-Interactive and
Information-Theoretic Secure Verifiable Secret Sharing*, CRYPTO 1991. -/
public theorem_wanted collAdvantage_le_dlogAdvantage
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {q : ℕ} [NeZero q] [Fact q.Prime]
    {g : G} (hcard : Fintype.card G = q) (hgen : ∀ x : G, x ∈ Subgroup.zpowers g)
    {S : Type*} [Fintype S] [Nonempty S] :
    (∀ (α : ZMod q) (x x' : ZMod q × ZMod q),
      IsCollision ((hashFamily q g).hash (gpow g α)) (x, x') →
        x'.2 - x.2 ≠ 0 ∧ α = (x.1 - x'.1) / (x'.2 - x.2)) ∧
      ∀ (A : CollisionFinder G (ZMod q × ZMod q) S),
        A.coins = uniformOfFintype S →
          collAdvantage (hashFamily q g) A ≤ dlogAdvantage q g (solver A)

end Cslib.Crypto.DiscreteLogHash
