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
Principal `0` observes ciphertext from principal `2` in the positive tests and from principal `0`
in the self-origin regression. The private key matching `false` is `true`.
-/

namespace Cslib.Security.SymbolicProtocols.BAN.Tests

open Formula

local notation "F" => Formula Nat Bool Nat
local notation "x" => (Formula.atom 0 : F)
local notation "y" => (Formula.atom 1 : F)
local notation "s" => (Formula.atom 2 : F)
local notation "⊢₀" => Derives Bool.not

-- The same two conjuncts occur under freshness, even with a duplicated `y` on the left.
example : SynEquiv (.fresh (.conj (.conj x y) y)) (.fresh (.conj y x)) :=
  .fresh (SynEquiv.trans (.assoc x y y)
    (SynEquiv.trans (.conj (.refl x) (.idem y)) (.comm x y)))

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

-- In this test model, an observation can contain only self-originated ciphertexts (possibly
-- conjoined). The model never validates an utterance, and it tracks belief and jurisdiction
-- premises recursively so those rules cannot introduce one indirectly.
private def ownCiphertexts (p : Nat) : F → Prop
  | .encryptFrom _ _ r => r = p
  | .conj a b => ownCiphertexts p a ∧ ownCiphertexts p b
  | _ => False

private theorem ownCiphertexts_iff {a b : F} (h : SynEquiv a b) (p : Nat) :
    ownCiphertexts p a ↔ ownCiphertexts p b := by
  induction h <;> simp_all [ownCiphertexts, and_assoc, and_comm]

private def valid : F → Prop
  | .conj a b => valid a ∧ valid b
  | .believes _ a | .controls _ a => valid a
  | .sees p a => ownCiphertexts p a
  | .onceSaid .. => False
  | _ => True

private theorem valid_iff {a b : F} (h : SynEquiv a b) : valid a ↔ valid b := by
  induction h <;> simp_all [valid, and_assoc, and_comm]
  exact ownCiphertexts_iff (by assumption) _

private theorem valid_of_derives {Δ : Set F} (hΔ : ∀ f ∈ Δ, valid f) {f : F}
    (h : ⊢₀ Δ f) : valid f := by
  induction h with
  | hyp hf => exact hΔ _ hf
  | congr _ he ih => exact (valid_iff he).mp ih
  | messageMeaningSharedKey _ _ hne _ ih | messageMeaningPublicKey _ _ hne _ ih =>
    exact hne ih
  | messageMeaningSharedSecret _ _ _ ih | nonceVerification _ _ _ _ ih => exact False.elim ih
  | jurisdiction _ _ _ ih => exact ih
  | believesConj _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | believesConjLeft _ ih | believesBelievesConjLeft _ ih => exact ih.1
  | believesOnceSaidConjLeft _ ih => exact False.elim ih
  | seesConjLeft _ ih => exact ih.1
  | seesConjRight _ ih => exact ih.2
  | seesCombined _ ih => exact False.elim ih
  | seesSharedKey _ _ hne _ ih | seesOwnPublicKey _ _ hne _ ih | seesInverseKey _ _ hne _ ih =>
    exact False.elim (hne ih)
  | freshConjLeft _ _ | freshConjRight _ _ | freshEncryptFrom _ _ => exact True.intro

-- Include the right key beliefs for every encrypted rule and both matching ciphertexts.
-- Origin is the only reason the encrypted rules cannot use these observations.
private def selfContext : Set F := {f |
  f = .believes 0 (.goodSharedKey 1 0 false) ∨ f = .believes 0 (.publicKey 0 false) ∨
  f = .believes 0 (.publicKey 1 false) ∨ f = .sees 0 (.encryptFrom x false 0) ∨
  f = .sees 0 (.encryptFrom x true 0)}

example : (¬ ⊢₀ selfContext (.believes 0 (.onceSaid 1 x))) ∧ (¬ ⊢₀ selfContext (.sees 0 x)) := by
  have hΓ : ∀ f ∈ selfContext, valid f := by
    intro f hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [valid, ownCiphertexts]
  exact ⟨fun h => valid_of_derives hΓ h, fun h => valid_of_derives hΓ h⟩

-- Without hypotheses there is no derivation, including by conjunction replacement.
example (f : F) : ¬ ⊢₀ (∅ : Set F) f := by
  intro h
  induction h <;> assumption

variable {Γ : Set F}

-- The key premise uses the observer-first order in Section 4.1, not the rule's order.
example (hKey : believes 0 (.goodSharedKey 0 1 false) ∈ Γ)
    (hSeen : sees 0 (.encryptFrom x false 2) ∈ Γ) : ⊢₀ Γ (.believes 0 (.onceSaid 1 x)) :=
  .messageMeaningSharedKey (.congr (.hyp hKey) (.believes (.swapSharedKey 0 1 false)))
    (.hyp hSeen) (by decide)

example (hKey : believes 0 (.publicKey 1 false) ∈ Γ)
    (hSeen : sees 0 (.encryptFrom x true 2) ∈ Γ) : ⊢₀ Γ (.believes 0 (.onceSaid 1 x)) :=
  .messageMeaningPublicKey (.hyp hKey) (.hyp hSeen) (by decide)

example (hSecret : believes 0 (.sharedSecret 0 1 s) ∈ Γ)
    (hSeen : sees 0 (.combineWithSecret x s) ∈ Γ) : ⊢₀ Γ (.believes 0 (.onceSaid 1 x)) :=
  .messageMeaningSharedSecret (.congr (.hyp hSecret) (.believes (.swapSharedSecret 0 1 s))) (.hyp hSeen)

-- Two distinct beliefs can be joined, with no other hypotheses.
example : ⊢₀ ({f : F | f = believes 0 x ∨ f = believes 0 y} : Set F)
    (.believes 0 (.conj x y)) :=
  .believesConj (.hyp (Or.inl rfl)) (.hyp (Or.inr rfl))

example (h : believes 0 (.conj x y) ∈ Γ) : ⊢₀ Γ (.believes 0 x) ∧ ⊢₀ Γ (.believes 0 y) :=
  ⟨.believesConjLeft (.hyp h), .believesConjLeft (.congr (.hyp h) (.believes (.comm x y)))⟩

example (h : believes 0 (.believes 1 (.conj x y)) ∈ Γ) :
    ⊢₀ Γ (.believes 0 (.believes 1 x)) ∧ ⊢₀ Γ (.believes 0 (.believes 1 y)) :=
  ⟨.believesBelievesConjLeft (.hyp h),
    .believesBelievesConjLeft (.congr (.hyp h) (.believes (.believes (.comm x y))))⟩

example (h : believes 0 (.onceSaid 1 (.conj x y)) ∈ Γ) :
    ⊢₀ Γ (.believes 0 (.onceSaid 1 x)) ∧ ⊢₀ Γ (.believes 0 (.onceSaid 1 y)) :=
  ⟨.believesOnceSaidConjLeft (.hyp h),
    .believesOnceSaidConjLeft (.congr (.hyp h) (.believes (.onceSaid (.comm x y))))⟩

example (hSeen : sees 0 (.conj x y) ∈ Γ) : ⊢₀ Γ (.sees 0 x) ∧ ⊢₀ Γ (.sees 0 y) :=
  ⟨.seesConjLeft (.hyp hSeen), .seesConjRight (.hyp hSeen)⟩

example (hSeen : sees 0 (.combineWithSecret x s) ∈ Γ) : ⊢₀ Γ (.sees 0 x) :=
  .seesCombined (.hyp hSeen)

example (hKey : believes 0 (.goodSharedKey 0 1 false) ∈ Γ)
    (hSeen : sees 0 (.encryptFrom x false 2) ∈ Γ) : ⊢₀ Γ (.sees 0 x) :=
  .seesSharedKey (.congr (.hyp hKey) (.believes (.swapSharedKey 0 1 false))) (.hyp hSeen) (by decide)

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

-- Freshness of the payload alone suffices: no key belief, observation or origin check is needed.
example : ⊢₀ ({f : F | f = believes 0 (.fresh x)} : Set F)
    (.believes 0 (.fresh (.encryptFrom x false 0))) :=
  .freshEncryptFrom (.hyp rfl)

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

-- The belief about the session key in the idealized Kerberos Message 2 example
-- (Burrows, Abadi and Needham, Section 4.1, p. 27). The delegation is already instantiated.
section Kerberos

local notation "KF" => Formula Nat Nat Nat
local notation "timestamp" => (Formula.atom 0 : KF)
local notation "sessionKey" => (Formula.goodSharedKey 0 1 1 : KF)
local notation "clearPart" => Formula.conj timestamp sessionKey
local notation "ticket" => Formula.encryptFrom clearPart 2 2

private def messageTwoContext : Set KF := {f |
  f = .believes 0 (.goodSharedKey 0 2 0) ∨ f = .believes 0 (.fresh timestamp) ∨
  f = .believes 0 (.controls 2 sessionKey) ∨
  f = .sees 0 (.encryptFrom (.conj clearPart ticket) 0 2)}

example : Derives id messageTwoContext (.believes 0 sessionKey) := by
  have hKey : Derives id messageTwoContext (.believes 0 (.goodSharedKey 2 0 0)) :=
    .congr (.hyp (Or.inl rfl)) (.believes (.swapSharedKey 0 2 0))
  have hSaid : Derives id messageTwoContext (.believes 0 (.onceSaid 2 (.conj clearPart ticket))) :=
    .messageMeaningSharedKey hKey (.hyp (Or.inr (Or.inr (Or.inr rfl)))) (by decide)
  have hFresh : Derives id messageTwoContext (.believes 0 (.fresh clearPart)) :=
    .freshConjLeft (.hyp (Or.inr (Or.inl rfl)))
  have hBelief : Derives id messageTwoContext (.believes 0 (.believes 2 clearPart)) :=
    .nonceVerification hFresh (.believesOnceSaidConjLeft hSaid) (by simp)
  have hBeliefKey : Derives id messageTwoContext (.believes 0 (.believes 2 sessionKey)) :=
    .believesBelievesConjLeft (.congr hBelief (.believes (.believes (.comm _ _))))
  exact .jurisdiction (.hyp (Or.inr (Or.inr (Or.inl rfl)))) hBeliefKey

end Kerberos

end Cslib.Security.SymbolicProtocols.BAN.Tests
