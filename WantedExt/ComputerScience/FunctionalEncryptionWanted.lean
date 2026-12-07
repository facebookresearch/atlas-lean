/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Games

/-!
# Functional encryption and its semantic-security experiment

The algorithms and perfect correctness follow Boneh, Sahai and Waters,
*Functional Encryption: Definitions and Challenges*, TCC 2011, LNCS 6597.
The adaptive challenge experiment also follows Boneh and Shoup,
*A Graduate Course in Applied Cryptography*, version 0.6, 2023.

These are fixed-parameter probability distributions. The framework models adaptive oracle
queries and private coins, without a computational running-time or asymptotic security claim.
The experiment's two challenge worlds can be compared using `Framework.advantage`.
-/

@[expose] public section

namespace Cslib.Crypto.FunctionalEncryption

open Framework

/-- A functional-encryption scheme for `F`, with probabilistic setup, key generation and
encryption, deterministic decryption, and perfect correctness on their supports. -/
structure Scheme (K M Y PK MSK SK C : Type*) (F : K × M → Y) where
  /-- Setup produces the master public and secret keys. -/
  setup : PMF (PK × MSK)
  /-- Generate a functional decryption key for an identifier. -/
  keygen : MSK → K → PMF SK
  /-- Encrypt a message using the master public key. -/
  enc : PK → M → PMF C
  /-- Decrypt to the value of the functionality. -/
  dec : SK → C → Y
  /-- Every possible generated key decrypts every possible encryption correctly. -/
  correct : ∀ kp ∈ setup.support, ∀ κ, ∀ sk ∈ (keygen kp.2 κ).support,
    ∀ m, ∀ c ∈ (enc kp.1 m).support, dec sk c = F (κ, m)

/-- A two-stage adversary, given the master public key and the null-identifier key.
Both stages can adaptively query functional keys; the first returns the challenge pair
and a continuation receiving its encryption. Private random coins are sampled up front. -/
structure Adversary (K M PK SK C R : Type*) where
  /-- The distribution of the adversary's private coins. -/
  coins : PMF R
  /-- Adaptive key queries before and after the challenge, with state in the continuation. -/
  run : PK → SK → R → OracleComp K SK ((M × M) × (C → OracleComp K SK Bool))

/-- The challenge pair agrees under the functionality for the null identifier and every
identifier occurring in the key-query transcript. -/
def Valid {K M Y SK : Type*} (F : K × M → Y) (ε : K) (m : M × M)
    (queries : List (K × SK)) : Prop :=
  F (ε, m.1) = F (ε, m.2) ∧ ∀ p ∈ queries, F (p.1, m.1) = F (p.1, m.2)

/-- **Functional-encryption semantic-security experiment.** For a functionality `F` and
null identifier `ε`, use a perfectly correct `Scheme F`. Sample its master keys and the
adversary's coins, give the adversary the master public key and a freshly generated `sk_ε`,
and answer adaptive key queries in both stages with fresh key-generation randomness.
Encrypt exactly one message of the first stage's challenge pair, selected by `b`.
Output the adversary's bit only if `F` agrees on the pair for `ε` and every identifier
queried in either stage; otherwise output `0` (`false`). The subtype specifies the exact
distribution for each challenge bit, including the abort outcome.

The null key is generated: the adversary receives `S.keygen kp.2 ε`, whatever it contains. This
differs from Boneh, Sahai and Waters, §2 ("The empty key"), where the key for the empty
identifier is itself empty, so evaluating the public leakage function needs no master-secret
data. Returning `false` on challenge pairs or queries that are not admissible is this
definition's extension of their §4 game, which restricts the adversary to admissible ones.

Sources: D. Boneh, A. Sahai and B. Waters, *Functional Encryption: Definitions and Challenges*,
TCC 2011, LNCS 6597; D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6, 2023. This states the concrete adaptive indistinguishability experiment. -/
def_wanted semanticSecurityExperiment {K M Y PK MSK SK C R : Type*}
    (F : K × M → Y) (ε : K) (S : Scheme K M Y PK MSK SK C F)
    (A : Adversary K M PK SK C R) :
    { experiment : Bool → PMF Bool // ∀ b, experiment b =
      S.setup.bind fun kp => A.coins.bind fun r =>
        (S.keygen kp.2 ε).bind fun skε =>
          (OracleComp.evalLog (S.keygen kp.2) (A.run kp.1 skε r)).bind fun pre =>
            (S.enc kp.1 (pick pre.1.1 b)).bind fun c =>
              (OracleComp.evalLog (S.keygen kp.2) (pre.1.2 c)).map fun post =>
                @ite Bool (Valid F ε pre.1.1 (pre.2 ++ post.2))
                  (Classical.propDecidable _) post.1 false }

end Cslib.Crypto.FunctionalEncryption
