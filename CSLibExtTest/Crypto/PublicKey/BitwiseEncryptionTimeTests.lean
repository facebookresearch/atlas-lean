/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.BitwiseEncryptionTime

/-!
# Tests for bit-by-bit encryption security with explicit reduction cost

Three-bit words with the all-true/all-false adversary exercise the concrete advantage
bound, the reduction-guess equality and the transition-count bound, on a concrete
identity encryption with one-step subroutines. The exact runtime is four: one step
choosing, one guessing and two encrypting, skipping the challenge coordinate. The security
transfer is exercised on a message-ignoring bit scheme, secure against every adversary
family, with every word-adversary family admissible.

Source: C. Gentry, "Fully Homomorphic Encryption Using Ideal Lattices", STOC 2009,
pp. 169–178; D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography",
version 0.6, 2023, Section 11.3.2, Theorem 11.1 and its proof.
-/

open Cslib.Crypto.PublicKey
open Cslib.Crypto.Framework

namespace CSLibExtTest.ComputerScience.BitwiseEncryption

private def testLength : ℕ → ℕ := fun _ => 3

private theorem testLength_poly : ∃ d N : ℕ, ∀ n, N ≤ n → testLength n ≤ n ^ d :=
  ⟨1, 3, fun n hn => by simpa [testLength] using hn⟩

private noncomputable def testAdversary {PK : Type*} :
    PubCPAAdversary (Fin 3 → Bool) PK (Fin 3 → Bool) Unit where
  coins := PMF.pure ()
  choose _ _ := ((fun _ => true), (fun _ => false))
  guess _ cs _ := cs ⟨0, by decide⟩

private def oneStepSubroutine {I O : Type} (f : I → O) : BitwiseSubroutine I O where
  State := O × Bool
  start x := (f x, false)
  step s := if s.2 then none else some (s.1, true)
  output := Prod.fst
  terminates := fun _ => ⟨1, rfl⟩

private theorem oneStepSubroutine_time {I O : Type} (f : I → O) (x : I) :
    (oneStepSubroutine f).time x = 1 := by
  classical
  apply (Nat.find_eq_iff _).2
  refine ⟨rfl, ?_⟩
  intro n hn
  have hn0 : n = 0 := by omega
  subst n
  simp [oneStepSubroutine]

private theorem oneStepSubroutine_run {I O : Type} (f : I → O) (x : I) :
    (oneStepSubroutine f).run x = f x := by
  simp only [BitwiseSubroutine.run, oneStepSubroutine_time]
  rfl

private noncomputable def testE : (n : ℕ) → PKEScheme Bool Unit Unit Bool :=
  fun _ => ⟨PMF.pure ((), ()), fun _ m => PMF.pure m, fun _ c => some c⟩

private def testEncR : (n : ℕ) → Unit → Bool → Unit → Bool :=
  fun _ _ m _ => m

private noncomputable def testρ : (n : ℕ) → PMF Unit :=
  fun _ => PMF.pure ()

private theorem test_hE :
    ∀ n pk m, (testE n).enc pk m = (testρ n).map (testEncR n pk m) := by
  intro n pk m
  simp [testE, testρ, testEncR, PMF.pure_map]

private def testChoose : BitwiseSubroutine (Unit × Unit)
    ((Fin 3 → Bool) × (Fin 3 → Bool)) :=
  oneStepSubroutine fun _ => ((fun _ => true), (fun _ => false))

private def testGuess : BitwiseSubroutine (Unit × (Fin 3 → Bool) × Unit) Bool :=
  oneStepSubroutine fun p => p.2.1 ⟨0, by decide⟩

private def testEncrypt : BitwiseSubroutine (Unit × Bool × Unit) Bool :=
  oneStepSubroutine fun p => p.2.1

private theorem testChoose_run :
    ∀ pk r, testChoose.run (pk, r) = testAdversary.choose pk r := by
  intro pk r
  exact oneStepSubroutine_run _ _

private theorem testGuess_run :
    ∀ pk cs r, testGuess.run (pk, cs, r) = testAdversary.guess pk cs r := by
  intro pk cs r
  exact oneStepSubroutine_run _ _

private theorem testEncrypt_run :
    ∀ pk m rs, testEncrypt.run (pk, m, rs) = testEncR 0 pk m rs := by
  intro pk m rs
  exact oneStepSubroutine_run _ _

private theorem test_timeA :
    ∀ pk r cs, testChoose.time (pk, r) + testGuess.time (pk, cs, r) ≤ 2 := by
  intro pk r cs
  simp [testChoose, testGuess, oneStepSubroutine_time]

private theorem test_timeEnc :
    ∀ pk m rs, testEncrypt.time (pk, m, rs) ≤ 1 := by
  intro pk m rs
  simp [testEncrypt, oneStepSubroutine_time]

private theorem test_coordinate (j : Fin 3) :
    (j : ℕ) ∈ (Bitwise.coordinate 3).support := by
  rw [Bitwise.coordinate_of_neZero, PMF.support_map]
  exact ⟨j, by simp [PMF.mem_support_iff], rfl⟩

private theorem test_runtime (b : Bool) (pk r : Unit) (j : Fin 3)
    (rs : Fin 3 → Unit) (c : Bool) :
    (bitwiseReductionRun testChoose testGuess testEncrypt b pk r j rs c).2 = 4 ∧
      (bitwiseReductionRun testChoose testGuess testEncrypt b pk r j rs c).1 =
        if (j : ℕ) = 0 then c else false := by
  have hj : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2 := by omega
  rcases hj with hj | hj | hj <;>
    simp [bitwiseReductionRun, testChoose, testGuess, testEncrypt, oneStepSubroutine_time,
      oneStepSubroutine_run, Fin.sum_univ_succ, Bitwise.hybridWord, hj]

/-- Three-bit words with identity encryption and one-step subroutines satisfy the
concrete bound, the reduction-guess equality and the transition-count bound. Only the second
conjunct of `pubCPASecure_bitwiseScheme_with_time` is used, which holds whatever the
admissibility classes, so they are empty here; `test_transfer` exercises the first. -/
private theorem test_concrete :
    ∃ b : Bool,
      pubCpaAdvantage (bitwiseScheme (testE 0) 3) testAdversary ≤
        2 * 3 * pubCpaAdvantage (testE 0)
          (bitwiseReduction (testEncR 0) (testρ 0) testAdversary b) ∧
      ∀ (pk : Unit) (r : Unit) (j : Fin 3) (rs : Fin 3 → Unit) (c : Bool),
        (j : ℕ) ∈ (Bitwise.coordinate 3).support ∧
          (bitwiseReductionRun testChoose testGuess testEncrypt b pk r j rs c).1 =
            (bitwiseReduction (testEncR 0) (testρ 0) testAdversary b).guess pk c (r, j, rs) ∧
          (bitwiseReductionRun testChoose testGuess testEncrypt b pk r j rs c).2 = 4 ∧
          (bitwiseReductionRun testChoose testGuess testEncrypt b pk r j rs c).2 ≤ 2 + 3 * 1 ∧
          (bitwiseReductionRun testChoose testGuess testEncrypt b pk r j rs c).1 =
            if (j : ℕ) = 0 then c else false := by
  have hmain := pubCPASecure_bitwiseScheme_with_time (R := fun _ => Unit)
    (C := fun _ => Bool) testE testLength testEncR testρ test_hE
    (fun _ => False) (fun _ => False) testLength_poly
    (fun _ h => False.elim h) (fun _ h => False.elim h)
  obtain ⟨b, hb, htime⟩ := hmain.2 0 testAdversary testChoose testGuess testEncrypt 2 1
    testChoose_run testGuess_run testEncrypt_run test_timeA test_timeEnc
  refine ⟨b, hb, ?_⟩
  intro pk r j rs c
  have hsupport := test_coordinate j
  obtain ⟨hout, hcost⟩ := htime pk r j rs c hsupport
  obtain ⟨hexact, hguess⟩ := test_runtime b pk r j rs c
  exact ⟨hsupport, hout, hexact, hcost, hguess⟩

private noncomputable def blindE : (n : ℕ) → PKEScheme Bool Unit Unit Unit :=
  fun _ => ⟨PMF.pure ((), ()), fun _ _ => PMF.pure (), fun _ _ => none⟩

private theorem pubCpaAdvantage_blindE {R : Type*} (n : ℕ)
    (B : PubCPAAdversary Bool Unit Unit R) : pubCpaAdvantage (blindE n) B = 0 := by
  rw [pubCpaAdvantage_eq]
  have h : pubCpaExp (blindE n) B true = pubCpaExp (blindE n) B false := rfl
  rw [h, advantage_self, zero_div]

/-- The security transfer of three-bit words, with every word-adversary and bit-adversary
family admissible: the message-ignoring bit scheme `blindE` has advantage zero against every
adversary, so it is secure, and the word scheme is secure. -/
private theorem test_transfer :
    PubCPASecure (fun n => bitwiseScheme (blindE n) 3) (fun _ => Unit) fun _ => True :=
  (pubCPASecure_bitwiseScheme_with_time (R := fun _ => Unit) (Rnd := fun _ => Unit)
    (C := fun _ => Unit) blindE testLength (fun _ _ _ _ => ()) (fun _ => PMF.pure ())
    (fun _ _ _ => (PMF.pure_map (fun _ => ()) ()).symm) (fun _ => True) (fun _ => True)
    testLength_poly (fun _ _ _ => trivial)
    (fun B _ => negligibleAdv_zero.mono fun n => (pubCpaAdvantage_blindE n (B n)).le)).1

end CSLibExtTest.ComputerScience.BitwiseEncryption
