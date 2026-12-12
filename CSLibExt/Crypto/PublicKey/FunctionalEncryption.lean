/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Advantage
public import CSLibExt.Crypto.Framework.Oracle

/-!
# Functional encryption and adaptive semantic security

A functional-encryption scheme for `F : K → M → Y` has a distinguished empty key, randomized
setup and key generation, randomized encryption, and deterministic decryption. Perfect correctness
means that every supported setup, functional-key and ciphertext sample decrypts to `F k m`.

The two-stage adversary below receives the master public key and a functional key for the empty
identifier. Both stages are adaptive oracle computations for functional-key generation. The first
stage chooses two challenge messages; after encryption of the message selected by a fixed challenge
bit, the second stage returns a guess. Logged oracle queries enforce the standard admissibility
condition: the two messages must have equal functionality values for the empty key and every queried
identifier, before and after the challenge. An inadmissible transcript returns `false`.

This is the game-based definition of Boneh, Sahai and Waters,
*Functional Encryption: Definitions and Challenges* (TCC 2011), Sections 2 and 4, in a
concrete discrete-probability model. The experiment uses adaptive oracle computations but does not
attach the framework's running-time or asymptotic admissibility predicates. This file therefore
defines the experiment and its advantage, not a claim of security against every adversary.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey

open Cslib.Crypto.Framework

/-- **Functional encryption.** A scheme for `F : K → M → Y` has a distinguished empty
identifier, a distribution on master public/secret-key pairs, randomized functional-key generation,
randomized encryption, and deterministic decryption. Perfect correctness is stated support-wise:
every supported functional key and ciphertext under every supported setup pair decrypts to `F k m`.

Boneh, Sahai and Waters, *Functional Encryption: Definitions and Challenges*, Definition 2, require
correctness with probability one. Their key space contains a distinguished empty key whose
functional key represents the information intentionally leaked by a ciphertext. -/
structure FunctionalEncryption (K M Y MPK MSK SK C : Type*) (F : K → M → Y) where
  /-- The distinguished empty identifier. -/
  emptyKey : K
  /-- Randomized setup, producing master public and secret keys. -/
  setup : PMF (MPK × MSK)
  /-- Randomized functional-key generation for an identifier. -/
  keygen : MSK → K → PMF SK
  /-- Randomized encryption under the master public key. -/
  enc : MPK → M → PMF C
  /-- Deterministic functional decryption. -/
  dec : SK → C → Y
  /-- Every supported execution decrypts to the prescribed functionality value. -/
  correct : ∀ kp ∈ setup.support, ∀ k m, ∀ sk ∈ (keygen kp.2 k).support,
    ∀ c ∈ (enc kp.1 m).support, dec sk c = F k m

namespace FunctionalEncryption

variable {K M Y MPK MSK SK C R : Type*} {F : K → M → Y}

/-- **Adaptive functional-encryption adversary.** The adversary has explicit random coins and a
private state joining its two stages. Each stage is an adaptive oracle computation whose queries are
functional-key identifiers and whose answers are functional secret keys. The first stage, given the
master public key and the empty-key secret key, returns two messages and state; the second also sees
the challenge ciphertext and returns a bit. -/
structure Adversary (K M MPK SK C R : Type*) where
  /-- State passed from the challenge-message stage to the guessing stage. -/
  State : Type
  /-- Distribution of the adversary's explicit coins. -/
  coins : PMF R
  /-- Pre-challenge adaptive key queries, followed by two messages and state. -/
  choose : MPK → SK → R → OracleComp K SK (M × (M × State))
  /-- Post-challenge adaptive key queries, followed by the guess. -/
  guess : MPK → SK → C → State → R → OracleComp K SK Bool

/-- A challenge pair is admissible for a query transcript when the functionality has equal values on
the two messages for the empty identifier and every queried identifier. This is condition (1) of
Boneh, Sahai and Waters, Section 4. -/
def Admissible (S : FunctionalEncryption K M Y MPK MSK SK C F) (m₀ m₁ : M)
    (queries : List K) : Prop :=
  F S.emptyKey m₀ = F S.emptyKey m₁ ∧ ∀ k ∈ queries, F k m₀ = F k m₁

/-- **The adaptive semantic-security experiment with fixed challenge bit.** Setup and the empty
functional key are sampled first. The adversary makes adaptive functional-key queries before
choosing `m₀,m₁`, receives an encryption of the message selected by `b`, and may continue querying
before it guesses. Both query transcripts are logged. The experiment returns `false` for an
inadmissible pair, as required by the page's convention; otherwise it returns the adversary's guess.

This is the natural game of Boneh, Sahai and Waters, Section 4, with both pre- and post-challenge
key queries subject to their condition (1). Their presentation gives the adversary only the public
parameters; this formalization follows the page by also supplying the empty-key secret key and by
separately enforcing equality of the functionality at the empty key. -/
noncomputable def semanticExp
    (S : FunctionalEncryption K M Y MPK MSK SK C F)
    (A : Adversary K M MPK SK C R) (b : Bool) : PMF Bool := by
  classical
  exact S.setup.bind fun kp =>
    (S.keygen kp.2 S.emptyKey).bind fun skε =>
      A.coins.bind fun r =>
        (OracleComp.evalLog (S.keygen kp.2) (A.choose kp.1 skε r)).bind fun pre =>
          let m₀ := pre.1.1
          let m₁ := pre.1.2.1
          let st := pre.1.2.2
          (S.enc kp.1 (if b then m₁ else m₀)).bind fun c =>
            (OracleComp.evalLog (S.keygen kp.2) (A.guess kp.1 skε c st r)).map fun post =>
              let queries := (pre.2 ++ post.2).map Prod.fst
              if S.Admissible m₀ m₁ queries then post.1 else false

/-- The distinguishing advantage between the fixed-zero and fixed-one adaptive
semantic-security experiments. A computational security statement additionally restricts the
adversary by a running-time or asymptotic admissibility predicate. -/
noncomputable def semanticAdvantage
    (S : FunctionalEncryption K M Y MPK MSK SK C F)
    (A : Adversary K M MPK SK C R) : ℝ :=
  advantage (S.semanticExp A false) (S.semanticExp A true)

end FunctionalEncryption

end Cslib.Crypto.PublicKey
