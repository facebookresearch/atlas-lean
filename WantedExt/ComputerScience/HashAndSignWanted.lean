/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.HashFunction

/-!
# Hash-and-sign security reductions

This module records the two standard ways to extend a signature scheme to a new message space by
hashing before signing.

* `collisionScheme` samples one hash key during key generation, publishes it with the verification
  key, and signs the hash of the message.
* `targetCollisionScheme` samples a fresh hash key for every signature and signs the key together
  with the resulting digest.

`hashAndSignSecurity` states the concrete reductions. The first construction loses by the
collision-finding advantage. For a forger making at most `Q` signing queries, the second loses by
`Q` times the target-collision advantage. The Framework does not model running time, so the
statement records the reductions as existential adversaries and explicitly preserves the signing
query bound; admissible classes used for asymptotic security must additionally contain these
standard wrappers.

The hash-key law is `HashFamily.gen`; taking it to be uniform gives the constructions in the
source.

## Reference

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.4, 2017,
  Section 13.2, constructions (13.1) and (13.2), and Theorems 13.1 and 13.2.
-/

@[expose] public section

namespace Cslib.Crypto.Signatures.HashAndSign

open Cslib.Crypto.Framework

/-- Hash-and-sign with one public hash key: key generation samples both the signature key pair and
one hash key, signing hashes the message with that key, and verification recomputes the hash. The
hash key is retained in both the public and secret key so the `SigScheme` signing interface can use
it. -/
noncomputable def collisionScheme {M PK SK S K X : Type*}
    (Sg : SigScheme M PK SK S) (H : HashFamily K X M) :
    SigScheme X (PK × K) (SK × K) S where
  gen := Sg.gen.bind fun keys => H.gen.map fun k => ((keys.1, k), (keys.2, k))
  sign keys message := Sg.sign keys.1 (H.hash keys.2 message)
  verify keys message signature := Sg.verify keys.1 (H.hash keys.2 message) signature

/-- Hash-and-sign with a fresh hash key for each signature: signing samples `k`, signs
`(k, H k message)`, and returns `(signature, k)`; verification recomputes the digest using the
included key. -/
noncomputable def targetCollisionScheme {T PK SK S K X : Type*}
    (Sg : SigScheme (K × T) PK SK S) (H : HashFamily K X T) :
    SigScheme X PK SK (S × K) where
  gen := Sg.gen
  sign sk message := H.gen.bind fun k =>
    (Sg.sign sk (k, H.hash k message)).map fun signature => (signature, k)
  verify pk message signature :=
    Sg.verify pk (signature.2, H.hash signature.2 message) signature.1

/-- The concrete security claim for the one-key collision-resistant construction. Every forger
against `collisionScheme` yields a forger against the underlying signature scheme and a collision
finder whose advantages sum to at least the original forgery advantage. The signature reduction
preserves every signing-query bound. -/
def CollisionSecurity : Prop :=
  ∀ {M PK SK S K X R : Type*} [DecidableEq M] [DecidableEq X]
    (Sg : SigScheme M PK SK S) (H : HashFamily K X M)
    (A : SigForger X (PK × K) S R),
    ∃ (RS RH : Type*) (BS : SigForger M PK S RS) (BH : CollisionFinder K X RH),
      (∀ Q, A.QueryBounded Q → BS.QueryBounded Q) ∧
      sigAdvantage (collisionScheme Sg H) A ≤ sigAdvantage Sg BS + collAdvantage H BH

/-- The concrete security claim for the fresh-key target-collision-resistant construction. Every
forger making at most `Q` signing queries yields a `Q`-query forger against the underlying scheme
and a target-collision adversary such that the original advantage is at most the signature
advantage plus `Q` times the target-collision advantage. -/
def TargetCollisionSecurity : Prop :=
  ∀ {T PK SK S K X R : Type*} [DecidableEq T] [DecidableEq K] [DecidableEq X]
    (Sg : SigScheme (K × T) PK SK S) (H : HashFamily K X T) (Q : ℕ)
    (A : SigForger X PK (S × K) R),
    A.QueryBounded Q →
    ∃ (RS RH : Type*) (BS : SigForger (K × T) PK S RS) (BH : TCRAdversary K X RH),
      BS.QueryBounded Q ∧
      sigAdvantage (targetCollisionScheme Sg H) A ≤
        sigAdvantage Sg BS + (Q : ℝ) * tcrAdvantage H BH

/-- **Security of hash-and-sign.** Hashing with one public collision-resistant key preserves
signature security with an additive collision term. Hashing with an independently sampled key in
each signature preserves security with at most `Q` times the target-collision advantage for a
`Q`-query forger.

The reductions are the elementary wrappers of Boneh and Shoup, Theorems 13.1 and 13.2. -/
theorem_wanted hashAndSignSecurity : CollisionSecurity ∧ TargetCollisionSecurity

end Cslib.Crypto.Signatures.HashAndSign
