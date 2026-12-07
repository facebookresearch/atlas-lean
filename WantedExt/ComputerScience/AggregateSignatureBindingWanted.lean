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

namespace Cslib.Crypto.AggregateSignatureBinding

open Cslib.Crypto.Framework

/-- Aligned public-key and message vectors, including their common length. -/
abbrev Statement (PK M : Type) := Σ k : ℕ, (Fin k → PK) × (Fin k → M)

/-- Aggregation and vector verification extending the canonical signature scheme. -/
structure AggregateScheme (M PK SK S A : Type) where
  signature : SigScheme M PK SK S
  aggregate : (x : Statement PK M) → (Fin x.1 → S) → PMF A
  verify : Statement PK M → A → Bool

/-- The underlying signature scheme is correct, and individually valid signatures always aggregate
to an accepted aggregate. -/
def AggregateScheme.Correct {M PK SK S A : Type} (Sch : AggregateScheme M PK SK S A) : Prop :=
  Sch.signature.Correct ∧ ∀ x ss,
    (∀ i, Sch.signature.verify (x.2.1 i) (x.2.2 i) (ss i) = true) →
    ∀ a ∈ (Sch.aggregate x ss).support, Sch.verify x a = true

/-- Append the digest of both vectors and require it to match during verification. -/
noncomputable def appendHash {K M PK SK S A D : Type} [DecidableEq D]
    (Sch : AggregateScheme M PK SK S A) (H : HashFamily K (Statement PK M) D) (d : K) :
    AggregateScheme M PK SK S (A × D) where
  signature := Sch.signature
  aggregate x ss := (Sch.aggregate x ss).map fun a => (a, H.hash d x)
  verify x a := Sch.verify x a.1 && decide (H.hash d x = a.2)

/-- A binding adversary outputs one aggregate and two candidate vector pairs. -/
structure BindingAdversary (K PK M A R : Type) where
  coins : PMF R
  run : K → R → A × Statement PK M × Statement PK M

/-- Test the same aggregate against two distinct vector pairs under one public parameter. -/
noncomputable def bindingAdvantage {K M PK SK S A R : Type}
    [DecidableEq (Statement PK M)] (params : PMF K) (Sch : K → AggregateScheme M PK SK S A)
    (Adv : BindingAdversary K PK M A R) : ℝ :=
  winProb (params.bind fun d => Adv.coins.map fun r =>
    let out := Adv.run d r
    decide (out.2.1 ≠ out.2.2 ∧ (Sch d).verify out.2.1 out.1 = true ∧
      (Sch d).verify out.2.2 out.1 = true))

/-- The two vector pairs output by a binding adversary are the collision-finder output. -/
def bindingReduction {K PK M A D R : Type} (Adv : BindingAdversary K PK M (A × D) R) :
    CollisionFinder K (Statement PK M) R where
  coins := Adv.coins
  find d r := (Adv.run d r).2

/-- An aggregate forger sees the public system parameter and honest public key and can request
individual signatures on adaptively chosen messages. Other keys in its output are unrestricted. -/
structure Forger (K M PK S A R : Type) where
  coins : PMF R
  run : K → PK → R → OracleComp M S (Statement PK M × A)

/-- A fresh message occurs under the honest public key somewhere in the aggregate. -/
abbrev Fresh {M PK S : Type} (pk : PK) (x : Statement PK M) (log : List (M × S)) : Prop :=
  ∃ i : Fin x.1, x.2.1 i = pk ∧ x.2.2 i ∉ log.map Prod.fst

/-- Aggregate existential unforgeability with one honest challenge key: accept the output and
require an unqueried message under that key. The adversary chooses all other public keys. -/
noncomputable def forgeryAdvantage {K M PK SK S A R : Type} [DecidableEq M] [DecidableEq PK]
    (params : PMF K) (Sch : K → AggregateScheme M PK SK S A) (Adv : Forger K M PK S A R) : ℝ :=
  winProb (params.bind fun d => (Sch d).signature.gen.bind fun keys => Adv.coins.bind fun r =>
    (OracleComp.evalLog ((Sch d).signature.sign keys.2) (Adv.run d keys.1 r)).map fun out =>
      decide ((Sch d).verify out.1.1 out.1.2 = true ∧ Fresh keys.1 out.1.1 out.2))

/-- Simulate the public hash parameter independently, keep the signing oracle, and strip the
digest from the forged aggregate. The original scheme has the trivial system parameter `Unit`. -/
noncomputable def stripDigest {K M PK S A D R : Type}
    (H : HashFamily K (Statement PK M) D) (Adv : Forger K M PK S (A × D) R) :
    Forger Unit M PK S A (K × R) where
  coins := H.gen.bind fun d => Adv.coins.map fun r => (d, r)
  run _ pk dr := PFunctor.FreeM.bind (Adv.run dr.1 pk dr.2) fun out =>
    .pure (out.1, out.2.1)

/-- **Appending a collision-resistant hash makes aggregate signatures binding and preserves
unforgeability.** If the keyed hash family is collision resistant (against the admissible class
`AdmC`), generate a hash key independently as a public system parameter, append the hash of the
entire aligned public-key/message vector pair, and check it together with the underlying
aggregate signature.
The resulting scheme remains correct, has negligible probability of one aggregate verifying
under two distinct vector pairs, and preserves aggregate existential unforgeability.

Unforgeability uses the single honest challenge-key experiment with a signing oracle and
adversarially chosen remaining keys. Efficiency is represented by explicit admissible families,
as in the framework: `hbind` and `hstrip` require the collision extraction and digest-stripping
reductions to preserve admissibility, including independent hash-key generation. Query bounds
alone do not express polynomial time. Nonempty message and coin types exclude empty-type
vacuity; hash evaluation and the scheme algorithms are abstract, as in `HashFamily` and
`SigScheme`. For the computational interpretation, the classes are the intended efficient
algorithms, and hash evaluation and key generation are efficient.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, draft textbook,
version 0.6, 2023, aggregate-signature binding transform. -/
theorem_wanted appendHash_binding_and_unforgeability
    {K M PK SK S A D RB RF : ℕ → Type}
    [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (PK n)] [∀ n, DecidableEq (D n)]
    [∀ n, Nonempty (M n)] [∀ n, Nonempty (PK n)]
    [∀ n, Nonempty (RB n)] [∀ n, Nonempty (RF n)]
    (Sch : (n : ℕ) → AggregateScheme (M n) (PK n) (SK n) (S n) (A n))
    (H : (n : ℕ) → HashFamily (K n) (Statement (PK n) (M n)) (D n))
    (AdmB : ((n : ℕ) → BindingAdversary (K n) (PK n) (M n) (A n × D n) (RB n)) → Prop)
    (AdmC : ((n : ℕ) → CollisionFinder (K n) (Statement (PK n) (M n)) (RB n)) → Prop)
    (AdmF : ((n : ℕ) → Forger (K n) (M n) (PK n) (S n) (A n × D n) (RF n)) → Prop)
    (AdmU : ((n : ℕ) → Forger Unit (M n) (PK n) (S n) (A n) (K n × RF n)) → Prop)
    (hcorrect : ∀ n, (Sch n).Correct)
    (hbind : ∀ Adv, AdmB Adv → AdmC (fun n => bindingReduction (Adv n)))
    (hstrip : ∀ Adv, AdmF Adv → AdmU (fun n => stripDigest (H n) (Adv n)))
    (hcollision : CollisionResistant H RB AdmC)
    (hunforgeable : AsymptoticallySecure
      (fun n Adv => forgeryAdvantage (PMF.pure ()) (fun _ => Sch n) Adv) AdmU) :
    (∀ n d, (appendHash (Sch n) (H n) d).Correct) ∧
    AsymptoticallySecure
      (fun n Adv => bindingAdvantage (H n).gen (appendHash (Sch n) (H n)) Adv) AdmB ∧
    AsymptoticallySecure
      (fun n Adv => forgeryAdvantage (H n).gen (appendHash (Sch n) (H n)) Adv) AdmF

end Cslib.Crypto.AggregateSignatureBinding

end
