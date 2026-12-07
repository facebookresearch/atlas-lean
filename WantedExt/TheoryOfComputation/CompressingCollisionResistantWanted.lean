/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.HashFunction

@[expose] public section

namespace Cslib.Crypto.Framework

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding
open Cslib.Probability.PMF

/-- The key-preserving map `(k, x) ↦ (k, H_k(x))`, represented on uniform input bits by
`decode`. The output uses the canonical encoding of the key encoding and digest. -/
def hashWithKey {K : ℕ → Type*} {input output : ℕ → ℕ}
    (H : (n : ℕ) → HashFamily (K n) (Fin (input n) → Bool) (Fin (output n) → Bool))
    (decode : (n : ℕ) → (Fin n → Bool) → K n × (Fin (input n) → Bool))
    (encodeKey : (n : ℕ) → K n → List Bool) (n : ℕ) (z : Fin n → Bool) : List Bool :=
  let p := decode n z
  bitEncode (encodeKey n p.1, List.ofFn ((H n).hash p.1 p.2))

/-- The collision finder that samples a target and independent inverter coins, inverts the
key and target digest, and returns the target together with the decoded answer's message. -/
noncomputable def collisionFinderOfInverter {K : ℕ → Type*} {input output : ℕ → ℕ}
    (H : (n : ℕ) → HashFamily (K n) (Fin (input n) → Bool) (Fin (output n) → Bool))
    (decode : (n : ℕ) → (Fin n → Bool) → K n × (Fin (input n) → Bool))
    (encodeKey : (n : ℕ) → K n → List Bool)
    (inv : ℕ × List Bool × List Bool → List Bool) (n m : ℕ) :
    CollisionFinder (K n) (Fin (input n) → Bool)
      ((Fin (input n) → Bool) × (Fin m → Bool)) where
  coins := uniformOfFintype _
  find k p :=
    let answer := inv (n, bitEncode (encodeKey n k, List.ofFn ((H n).hash k p.1)),
      List.ofFn p.2)
    (p.1, (decode n (fun i => answer.getD i.val false)).2)

/-- **Compressing collision-resistant hash families are one-way.** Let `H` hash `input n`-bit
messages to `output n`-bit digests. If `2^(output n) / 2^(input n)` is negligible and `H` is
collision resistant against a class admitting the collision finders obtained from every
uniform polynomial-time inverter with polynomially many coins, then `(k, x) ↦ (k, H_k(x))`
is one-way.

The family is indexed by the total number `n` of uniform input bits. The sampling condition
requires `decode` to produce exactly a key drawn from `H.gen` and an independent uniform
message; it permits nonuniform key generation. Key encodings are injective. The polynomial
output bound and uniform polynomial-time evaluator express the source's efficiency conditions,
which the abstract `HashFamily` does not impose. Admissibility of the explicit reduction is
stated separately because the framework's adversary class is a parameter.

Sources: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023, §8.11; O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*,
Cambridge University Press, 2004. -/
theorem_wanted CollisionResistant.isOneWayFunction_of_compressing
    {K : ℕ → Type*} {input output : ℕ → ℕ}
    (H : (n : ℕ) → HashFamily (K n) (Fin (input n) → Bool) (Fin (output n) → Bool))
    (decode : (n : ℕ) → (Fin n → Bool) → K n × (Fin (input n) → Bool))
    (encodeKey : (n : ℕ) → K n → List Bool)
    (hencode : ∀ n, Function.Injective (encodeKey n))
    (hsampling : ∀ n, (uniformOfFintype (Fin n → Bool)).map (decode n) =
      (H n).gen.bind fun k =>
        (uniformOfFintype (Fin (input n) → Bool)).map fun x => (k, x))
    (houtput : ∃ p : Polynomial ℕ, ∀ n z, (hashWithKey H decode encodeKey n z).length ≤ p.eval n)
    (heval : ∃ evalH : List Bool → List Bool, IsPolyTime evalH ∧
      ∀ n z, evalH (bitEncode (n, List.ofFn z)) = hashWithKey H decode encodeKey n z)
    (hcompress : Negligible (fun n => (2 : ℚ) ^ output n / (2 : ℚ) ^ input n))
    (Adm : (q : Polynomial ℕ) →
      ((n : ℕ) → CollisionFinder (K n) (Fin (input n) → Bool)
        ((Fin (input n) → Bool) × (Fin (q.eval n) → Bool))) → Prop)
    (hclosed : ∀ (q : Polynomial ℕ) (inv : ℕ × List Bool × List Bool → List Bool),
      IsPolyTime inv → Adm q (fun n => collisionFinderOfInverter H decode encodeKey inv n
        (q.eval n)))
    (hcoll : ∀ q : Polynomial ℕ, CollisionResistant H
      (fun n => (Fin (input n) → Bool) × (Fin (q.eval n) → Bool)) (Adm q)) :
    IsOneWayFunction (hashWithKey H decode encodeKey)

end Cslib.Crypto.Framework
