/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.BitwiseEncryption
import CSLibExt.Crypto.PublicKey.PKEWithCoins
import Mathlib.Tactic.FinCases

/-!
# Tests for bit-by-bit encryption of words

* One-bit words: the word scheme encrypts like the bit scheme, and the reduction puts its
  challenge at coordinate `0`.
* Empty words: for a scheme with explicit coins, the summed bound gives every adversary CPA
  advantage `0`.
* A scheme that sends the bit in the clear: an adversary on two-bit words that tells the
  all-zero word from the all-one word has advantage `1/2`, so one of the two reductions has
  advantage at least `1/8` against the bit scheme. The bound is not vacuous.
* Schemes with explicit uniform coins (`PKEWithCoins.toPKEScheme`) meet the coin hypothesis by
  definition.
* The direct reduction on three-bit words: at the middle coordinate it challenges on the two
  words' middle bits, and the word it hands back takes its prefix from the second word and its
  suffix from the first.
* The asymptotic clause applies to a family whose ciphertexts do not depend on the message, for
  word lengths `ℓ n = n`, with the class of all adversary families on both sides.
-/

namespace Cslib.Crypto.PublicKey.BitwiseEncryptionTests

open Cslib.Crypto.Framework Cslib.Crypto.PublicKey Cslib.Crypto.PublicKey.Bitwise
open Cslib.Probability.PMF (uniformOfFintype)

/-! ### One-bit and empty words -/

example {PK SK C : Type*} (S : PKEScheme Bool PK SK C) (pk : PK) (x : Fin 1 → Bool) :
    (bitwiseScheme S 1).enc pk x = (S.enc pk (x 0)).map fun c _ => c := by
  change (piPMF fun i => S.enc pk (x i)) = _
  rw [piPMF_succ]
  change ((S.enc pk (x 0)).bind fun a =>
    (PMF.pure Fin.elim0).map fun xs => (Fin.cons a xs : Fin 1 → C)) = _
  simp only [PMF.pure_map]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext a
  simp only [Function.comp_apply]
  congr 1
  funext i
  fin_cases i
  rfl

example : coordinate 1 = PMF.pure 0 := by
  rw [coordinate_of_neZero]
  have h : (Fin.val : Fin 1 → ℕ) = Function.const _ 0 := by
    funext i
    fin_cases i
    rfl
  rw [h, PMF.map_const]

example {PK SK C R Rnd : Type*} {S : PKEScheme Bool PK SK C} {encR : PK → Bool → Rnd → C}
    {ρ : PMF Rnd} (hS : ∀ pk m, S.enc pk m = ρ.map (encR pk m))
    (A : PubCPAAdversary (Fin 0 → Bool) PK (Fin 0 → C) R) :
    pubCpaAdvantage (bitwiseScheme S 0) A = 0 := by
  have h := pubCpaAdvantage_bitwiseScheme_le_add hS A
  simp only [Nat.cast_zero, zero_mul] at h
  exact le_antisymm h (abs_nonneg _)

/-! ### A scheme that sends the bit in the clear -/

private noncomputable def plain : PKEScheme Bool Unit Unit Bool where
  gen := PMF.pure ((), ())
  enc _ m := PMF.pure m
  dec _ c := some c

private noncomputable def distinguisher :
    PubCPAAdversary (Fin 2 → Bool) Unit (Fin 2 → Bool) Unit where
  coins := PMF.pure ()
  choose _ _ := (fun _ => false, fun _ => true)
  guess _ c _ := c 0

private theorem pubCpaExp_distinguisher (b : Bool) :
    pubCpaExp (bitwiseScheme plain 2) distinguisher b = PMF.pure b := by
  cases b <;> simp [pubCpaExp, bitwiseScheme, plain, distinguisher, piPMF_pure, PMF.pure_map]

private theorem pubCpaAdvantage_distinguisher :
    pubCpaAdvantage (bitwiseScheme plain 2) distinguisher = 1 / 2 := by
  rw [pubCpaAdvantage_eq, pubCpaExp_distinguisher, pubCpaExp_distinguisher]
  simp [advantage]

example : ∃ b, (1 : ℝ) / 8 ≤ pubCpaAdvantage plain
    (bitwiseReduction (fun _ m (_ : Unit) => m) (PMF.pure ()) distinguisher b) := by
  obtain ⟨b, hb⟩ := exists_pubCpaAdvantage_bitwiseScheme_le (S := plain)
    (encR := fun _ m (_ : Unit) => m) (ρ := PMF.pure ())
    (fun _ m => (PMF.pure_map (fun _ => m) ()).symm) distinguisher
  rw [pubCpaAdvantage_distinguisher] at hb
  exact ⟨b, by push_cast at hb; linarith⟩

/-! ### Schemes with explicit uniform coins -/

example {PK SK C R Rnd : Type*} [Fintype Rnd] [Nonempty Rnd] (S : PKEWithCoins Bool PK SK C Rnd)
    {ℓ : ℕ} (A : PubCPAAdversary (Fin ℓ → Bool) PK (Fin ℓ → C) R) :
    ∃ b, pubCpaAdvantage (bitwiseScheme S.toPKEScheme ℓ) A ≤
      2 * ℓ * pubCpaAdvantage S.toPKEScheme (bitwiseReduction S.enc (uniformOfFintype Rnd) A b) :=
  exists_pubCpaAdvantage_bitwiseScheme_le (fun _ _ => rfl) A

/-! ### The direct reduction -/

private noncomputable def directWitness : PubCPAAdversary (Fin 3 → Bool) Unit (Fin 3 → Bool) Unit where
  coins := PMF.pure ()
  choose _ _ := (fun _ => true, fun _ => false)
  guess _ w _ := decide (w = ![false, true, true])

-- At the middle coordinate the challenge pair is bit 1 of the first and the second word.
example : (directBitwiseReduction (fun _ m (_ : Unit) => m) (PMF.pure ()) directWitness).choose
    () ((), 1, fun _ => ()) = (true, false) := by
  decide

-- The reconstructed word is `![false, c, true]`: prefix from the second word, the challenge
-- ciphertext `c = true` at coordinate 1, suffix from the first word.
example : (directBitwiseReduction (fun _ m (_ : Unit) => m) (PMF.pure ()) directWitness).guess
    () true ((), 1, fun _ => ()) = true := by
  decide

/-! ### The asymptotic clause -/

private noncomputable def blind : PKEScheme Bool Unit Unit Unit where
  gen := PMF.pure ((), ())
  enc _ _ := PMF.pure ()
  dec _ _ := none

private theorem pubCpaAdvantage_blind {R : Type*} (B : PubCPAAdversary Bool Unit Unit R) :
    pubCpaAdvantage blind B = 0 := by
  rw [pubCpaAdvantage_eq]
  have h : pubCpaExp blind B true = pubCpaExp blind B false := rfl
  rw [h, advantage_self, zero_div]

example : PubCPASecure (fun n => bitwiseScheme blind n) (fun _ => Unit) fun _ => True := by
  refine (pubCPASecure_bitwiseScheme (R := fun _ => Unit) (Rnd := fun _ => Unit)
    (fun _ => blind) (fun n => n) (fun _ _ _ _ => ()) (fun _ => PMF.pure ())
    (fun _ _ _ => (PMF.pure_map (fun _ => ()) ()).symm) (fun _ => True) (fun _ => True)).2
    ⟨1, 0, fun n _ => by simp⟩ (fun _ _ _ => trivial) ?_
  intro B _
  exact negligibleAdv_zero.mono fun n => (pubCpaAdvantage_blind (B n)).le

end Cslib.Crypto.PublicKey.BitwiseEncryptionTests
