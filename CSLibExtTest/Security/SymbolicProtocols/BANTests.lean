/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.SymbolicProtocols.BAN

/-!
# Tests for the BAN logic of authentication

The examples use synthetic formulas over natural-number principals and atoms, and Boolean keys.
In the encrypted observations, principal `0` sees a ciphertext from `2`, while the key premise
can name principal `1`. The private key matching `false` is `true`.
-/

namespace Cslib.Security.SymbolicProtocols.BAN.Tests

open Formula

local notation "F" => Formula Nat Bool Nat
local notation "x" => (Formula.atom 0 : F)
local notation "y" => (Formula.atom 1 : F)
local notation "s" => (Formula.atom 2 : F)
local notation "⊢₀" => Derives Bool.not

-- The same two conjuncts occur under freshness, even with a duplicated `y` on the left.
example : ConjEquiv (.fresh (.conj (.conj x y) y)) (.fresh (.conj y x)) :=
  .fresh (ConjEquiv.trans (.assoc x y y)
    (ConjEquiv.trans (.conj (.refl x) (.idem y)) (.comm x y)))

-- Secret combination is not itself an encryption. Every leaf in this example is cleartext.
example : (believes 0 (.conj (.fresh (combineWithSecret x s))
    (.sees 1 (.controls 2 (.onceSaid 1 (.conj (.goodSharedKey 1 0 false)
      (.sharedSecret 1 0 (.publicKey 1 false)))))))).IsCleartext := by
  simp

example : ¬ (encryptFrom x false 2).IsCleartext :=
  not_isCleartext_encryptFrom

-- Encryption inside the secret argument still violates the cleartext side condition.
example : ¬ (conj x (.combineWithSecret y (.encryptFrom s false 2))).IsCleartext := by
  simp

example : ¬ (sharedSecret 1 0 (.believes 2 (.encryptFrom x false 1))).IsCleartext := by
  simp

example : 2 ≠ (0 : Nat) := by decide

-- No self-originated ciphertext can meet the non-self premise of an encrypted rule.
example : ¬ (0 ≠ (0 : Nat)) := fun h => h rfl

-- Without hypotheses there is no derivation, including by conjunction replacement.
example (f : F) : ¬ ⊢₀ (∅ : Set F) f := by
  intro h
  induction h <;> assumption

variable {Γ : Set F}

example (hKey : believes 0 (.goodSharedKey 1 0 false) ∈ Γ)
    (hSeen : sees 0 (.encryptFrom x false 2) ∈ Γ) : ⊢₀ Γ (.believes 0 (.onceSaid 1 x)) :=
  .messageMeaningSharedKey (.hyp hKey) (.hyp hSeen) (by decide)

example (hKey : believes 0 (.publicKey 1 false) ∈ Γ)
    (hSeen : sees 0 (.encryptFrom x true 2) ∈ Γ) : ⊢₀ Γ (.believes 0 (.onceSaid 1 x)) :=
  .messageMeaningPublicKey (.hyp hKey) (.hyp hSeen) (by decide)

example (hSecret : believes 0 (.sharedSecret 1 0 s) ∈ Γ)
    (hSeen : sees 0 (.combineWithSecret x s) ∈ Γ) : ⊢₀ Γ (.believes 0 (.onceSaid 1 x)) :=
  .messageMeaningSharedSecret (.hyp hSecret) (.hyp hSeen)

example (hSeen : sees 0 (.conj x y) ∈ Γ) : ⊢₀ Γ (.sees 0 x) ∧ ⊢₀ Γ (.sees 0 y) :=
  ⟨.seesConjLeft (.hyp hSeen), .seesConjRight (.hyp hSeen)⟩

example (hSeen : sees 0 (.combineWithSecret x s) ∈ Γ) : ⊢₀ Γ (.sees 0 x) :=
  .seesCombined (.hyp hSeen)

example (hKey : believes 0 (.goodSharedKey 1 0 false) ∈ Γ)
    (hSeen : sees 0 (.encryptFrom x false 2) ∈ Γ) : ⊢₀ Γ (.sees 0 x) :=
  .seesSharedKey (.hyp hKey) (.hyp hSeen) (by decide)

example (hKey : believes 0 (.publicKey 0 false) ∈ Γ)
    (hSeen : sees 0 (.encryptFrom x false 2) ∈ Γ) : ⊢₀ Γ (.sees 0 x) :=
  .seesOwnPublicKey (.hyp hKey) (.hyp hSeen) (by decide)

example (hKey : believes 0 (.publicKey 1 false) ∈ Γ)
    (hSeen : sees 0 (.encryptFrom x true 2) ∈ Γ) : ⊢₀ Γ (.sees 0 x) :=
  .seesInverseKey (.hyp hKey) (.hyp hSeen) (by decide)

example (hFresh : believes 0 (.fresh x) ∈ Γ) : ⊢₀ Γ (.believes 0 (.fresh (.conj x y))) :=
  .freshConjLeft (.hyp hFresh)

example (hFresh : believes 0 (.fresh y) ∈ Γ) : ⊢₀ Γ (.believes 0 (.fresh (.conj x y))) :=
  .freshConjRight (.hyp hFresh)

example (hSeen : sees 0 (.conj x y) ∈ Γ) : ⊢₀ Γ (.sees 0 (.conj y x)) :=
  .congr (.hyp hSeen) (.sees (.comm x y))

example (hFresh : believes 0 (.fresh (.conj x y)) ∈ Γ)
    (hSaid : believes 0 (.onceSaid 1 (.conj x y)) ∈ Γ) :
    ⊢₀ Γ (.believes 0 (.believes 1 (.conj x y))) :=
  .nonceVerification (.hyp hFresh) (.hyp hSaid) (by simp)

example (hAuthority : believes 0 (.controls 1 x) ∈ Γ)
    (hBelief : believes 0 (.believes 1 x) ∈ Γ) : ⊢₀ Γ (.believes 0 x) :=
  .jurisdiction (.hyp hAuthority) (.hyp hBelief)

-- A client supplies initial beliefs and one idealized observation, then applies three postulates.
example (hKey : believes 0 (.goodSharedKey 1 0 false) ∈ Γ)
    (hSeen : sees 0 (.encryptFrom x false 2) ∈ Γ) (hFresh : believes 0 (.fresh x) ∈ Γ)
    (hAuthority : believes 0 (.controls 1 x) ∈ Γ) : ⊢₀ Γ (.believes 0 x) :=
  .jurisdiction (.hyp hAuthority)
    (.nonceVerification (.hyp hFresh)
      (.messageMeaningSharedKey (.hyp hKey) (.hyp hSeen) (by decide)) (by simp))

end Cslib.Security.SymbolicProtocols.BAN.Tests
