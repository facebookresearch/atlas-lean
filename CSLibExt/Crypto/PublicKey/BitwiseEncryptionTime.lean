/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.BitwiseEncryption
public import CSLibExt.Crypto.PublicKey.BitwiseSubroutine
public import CSLibExt.ComputerScience.BitwiseEncryptionPubCPASecureBitwiseSchemeDirect
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-!
# Bit-by-bit encryption of words is IND-CPA secure, with explicit reduction cost

The costed run `bitwiseReductionRun` of the challenge-splicing reduction returns the
reduction's guess when the subroutines implement the adversary and the encryption
function (`bitwiseReductionRun_fst`, under `hChoose`, `hGuess` and `hEncrypt`), and takes
at most `tA + ℓ * tEnc` black-box subroutine transitions (`bitwiseReductionRun_snd_le`,
under `hA` and `hEnc`), where `tA` bounds the choosing-plus-guessing transition counts and
`tEnc` bounds one encryption. The concrete advantage bound `Adv(A) ≤ 2ℓ · Adv(B)` comes
from the imported `pubCPASecure_bitwiseScheme` and needs only the explicit-coin
representation `hE` and nonempty coin types. The security transfer adds polynomially bounded
word lengths `hLength`, admissible reductions `hAdmissible` and security `hsecure` of the bit
scheme. This module adds, for each coordinate in the support, the reduction-guess equality
and the transition-count bound (`pubCPASecure_bitwiseScheme_with_time`).

Source: C. Gentry, "Fully Homomorphic Encryption Using Ideal Lattices", STOC 2009,
pp. 169–178; D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography",
version 0.6, 2023, Section 11.3.2, Theorem 11.1 and its proof.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey

open Cslib.Crypto.Framework

private theorem bitwiseReductionRun_fst {PK C R Rnd : Type*} {ℓ : ℕ}
    (A : PubCPAAdversary (Fin ℓ → Bool) PK (Fin ℓ → C) R)
    (encR : PK → Bool → Rnd → C) (ρ : PMF Rnd)
    (choose : BitwiseSubroutine (PK × R) ((Fin ℓ → Bool) × (Fin ℓ → Bool)))
    (guess : BitwiseSubroutine (PK × (Fin ℓ → C) × R) Bool)
    (encrypt : BitwiseSubroutine (PK × Bool × Rnd) C)
    (b : Bool)
    (hChoose : ∀ pk r, choose.run (pk, r) = A.choose pk r)
    (hGuess : ∀ pk cs r, guess.run (pk, cs, r) = A.guess pk cs r)
    (hEncrypt : ∀ pk m rs, encrypt.run (pk, m, rs) = encR pk m rs)
    (pk : PK) (r : R) (j : ℕ) (rs : Fin ℓ → Rnd) (c : C) :
    (bitwiseReductionRun choose guess encrypt b pk r j rs c).1 =
      (bitwiseReduction encR ρ A b).guess pk c (r, j, rs) := by
  simp only [bitwiseReductionRun]
  rw [hGuess]
  simp only [bitwiseReduction]
  congr 1
  funext i
  split_ifs with h
  · rfl
  · rw [hEncrypt, hChoose]

private theorem bitwiseReductionRun_snd_le {PK C R Rnd : Type*} {ℓ : ℕ}
    (choose : BitwiseSubroutine (PK × R) ((Fin ℓ → Bool) × (Fin ℓ → Bool)))
    (guess : BitwiseSubroutine (PK × (Fin ℓ → C) × R) Bool)
    (encrypt : BitwiseSubroutine (PK × Bool × Rnd) C)
    (b : Bool) (tA tEnc : ℕ)
    (hA : ∀ pk r cs, choose.time (pk, r) + guess.time (pk, cs, r) ≤ tA)
    (hEnc : ∀ pk m rs, encrypt.time (pk, m, rs) ≤ tEnc)
    (pk : PK) (r : R) (j : ℕ) (rs : Fin ℓ → Rnd) (c : C) :
    (bitwiseReductionRun choose guess encrypt b pk r j rs c).2 ≤ tA + ℓ * tEnc := by
  simp only [bitwiseReductionRun]
  have hsum : (∑ i : Fin ℓ, if (i : ℕ) = j then 0 else
      encrypt.time (pk, Bitwise.hybridWord (pick (choose.run (pk, r)) b) j i, rs i)) ≤
      ℓ * tEnc := by
    calc (∑ i : Fin ℓ, if (i : ℕ) = j then 0 else
            encrypt.time (pk, Bitwise.hybridWord (pick (choose.run (pk, r)) b) j i, rs i))
            ≤ ∑ _ : Fin ℓ, tEnc := by
              apply Finset.sum_le_sum
              intro i _
              split_ifs with h
              · exact Nat.zero_le tEnc
              · exact hEnc _ _ _
        _ = ℓ * tEnc := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact add_le_add (hA pk r _) hsum

-- The conclusion's `∀`-binders are used only via `intro`, which shadows the statement
-- binders, so they are never explicitly referenced; the pinned statement keeps their names.
set_option linter.unusedVariables false in
/-- **Bit-by-bit encryption of words is IND-CPA secure.** Encrypt each bit
independently under the same public key. Every adversary choosing two words after
seeing that key has a challenge-splicing bit adversary `B` with
`Adv(A) ≤ 2ℓ · Adv(B)` and execution time at most `tA + ℓ * tEnc`.
The reduction samples a uniform coordinate and uses the hybrids replacing successive
prefixes by zeros. Both advantages use `|Pr[win] - 1/2|`.

Execution cost counts only black-box subroutine transitions in
`BitwiseSubroutine` and `bitwiseReductionRun`, with the chosen words cached.
The subroutines must implement the given adversary and encryption functions.
Let `tA` bound the sum of the choosing and guessing transition counts for every key,
adversary coin and ciphertext word, and let `tEnc` bound one encryption for every key, bit
and encryption coin.
Sampling the coordinate and coins, splicing ciphertexts, coordinate bookkeeping,
subroutine input loading, output reading and dispatch are free by convention.

If the bit scheme is IND-CPA secure against `AdmB`, the word scheme is IND-CPA secure against
`AdmA` under the following conditions. The security transfer requires polynomially bounded
word lengths and admissibility of both reductions of every admissible word-adversary family.
`AdmA` and `AdmB` specify the intended efficient implementations; `PubCPASecure` itself does not
supply a probabilistic polynomial-time machine model. Nonempty coin types and a
key- and message-independent explicit-coin representation are assumed. Boneh–Shoup,
Theorem 11.1, gives the direct hybrid between two message sequences. Here the two hybrids pass
through the all-zero word, giving the factor `2ℓ`. The transition-count bound uses the
black-box cost convention above.

Source: C. Gentry, "Fully Homomorphic Encryption Using Ideal Lattices", STOC 2009,
pp. 169–178; D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography",
version 0.6, 2023, Section 11.3.2, Theorem 11.1 and its proof. -/
public theorem pubCPASecure_bitwiseScheme_with_time
    {PK SK C R Rnd : ℕ → Type*} [∀ n, Nonempty (R n)] [∀ n, Nonempty (Rnd n)]
    (E : (n : ℕ) → PKEScheme Bool (PK n) (SK n) (C n)) (ℓ : ℕ → ℕ)
    (encR : (n : ℕ) → PK n → Bool → Rnd n → C n) (ρ : (n : ℕ) → PMF (Rnd n))
    (hE : ∀ n pk m, (E n).enc pk m = (ρ n).map (encR n pk m))
    (AdmA : ((n : ℕ) →
      PubCPAAdversary (Fin (ℓ n) → Bool) (PK n) (Fin (ℓ n) → C n) (R n)) → Prop)
    (AdmB : ((n : ℕ) →
      PubCPAAdversary Bool (PK n) (C n) (R n × ℕ × (Fin (ℓ n) → Rnd n))) → Prop)
    (hLength : ∃ d N : ℕ, ∀ n, N ≤ n → ℓ n ≤ n ^ d)
    (hAdmissible : ∀ A, AdmA A → ∀ b : Bool,
      AdmB (fun n => bitwiseReduction (encR n) (ρ n) (A n) b))
    (hsecure : PubCPASecure E (fun n => R n × ℕ × (Fin (ℓ n) → Rnd n)) AdmB) :
    PubCPASecure (fun n => bitwiseScheme (E n) (ℓ n)) R AdmA ∧
    ∀ (n : ℕ)
      (A : PubCPAAdversary (Fin (ℓ n) → Bool) (PK n) (Fin (ℓ n) → C n) (R n))
      (choose : BitwiseSubroutine (PK n × R n)
        ((Fin (ℓ n) → Bool) × (Fin (ℓ n) → Bool)))
      (guess : BitwiseSubroutine (PK n × (Fin (ℓ n) → C n) × R n) Bool)
      (encrypt : BitwiseSubroutine (PK n × Bool × Rnd n) (C n))
      (tA tEnc : ℕ)
      (hChoose : ∀ pk r, choose.run (pk, r) = A.choose pk r)
      (hGuess : ∀ pk cs r, guess.run (pk, cs, r) = A.guess pk cs r)
      (hEncrypt : ∀ pk m rs, encrypt.run (pk, m, rs) = encR n pk m rs)
      (hA : ∀ pk r cs, choose.time (pk, r) + guess.time (pk, cs, r) ≤ tA)
      (hEnc : ∀ pk m rs, encrypt.time (pk, m, rs) ≤ tEnc),
      ∃ b : Bool,
        let B := bitwiseReduction (encR n) (ρ n) A b
        pubCpaAdvantage (bitwiseScheme (E n) (ℓ n)) A ≤
          2 * ℓ n * pubCpaAdvantage (E n) B ∧
        ∀ pk r j rs c, j ∈ (Bitwise.coordinate (ℓ n)).support →
          (bitwiseReductionRun choose guess encrypt b pk r j rs c).1 =
            B.guess pk c (r, j, rs) ∧
          (bitwiseReductionRun choose guess encrypt b pk r j rs c).2 ≤
            tA + ℓ n * tEnc
    := by
  have hbase := pubCPASecure_bitwiseScheme E ℓ encR ρ hE AdmA AdmB
  refine ⟨hbase.2 hLength hAdmissible hsecure, ?_⟩
  intro n A choose guess encrypt tA tEnc hChoose hGuess hEncrypt hA hEnc
  obtain ⟨b, hb⟩ := hbase.1 n A
  refine ⟨b, hb, ?_⟩
  intro pk r j rs c _
  exact ⟨bitwiseReductionRun_fst A (encR n) (ρ n) choose guess encrypt b
    hChoose hGuess hEncrypt pk r j rs c,
    bitwiseReductionRun_snd_le choose guess encrypt b tA tEnc hA hEnc pk r j rs c⟩

end Cslib.Crypto.PublicKey

end
