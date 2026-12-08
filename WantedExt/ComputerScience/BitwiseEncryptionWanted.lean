/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.BitwiseEncryption
public import CSLibExt.Crypto.PublicKey.BitwiseSubroutine

@[expose] public section

namespace Cslib.Crypto.PublicKey

open Cslib.Crypto.Framework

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
theorem_wanted pubCPASecure_bitwiseScheme_with_time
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

/-- The direct hybrid reduction: choose a uniform coordinate, challenge on the two message
bits there, and encrypt all other coordinates independently with the public key. Coordinates
before the challenge use the second word, and coordinates after it use the first word. For
empty words, challenge on `false` twice. -/
noncomputable def directBitwiseReduction {PK C R Rnd : Type*} {ℓ : ℕ}
    (encR : PK → Bool → Rnd → C) (ρ : PMF Rnd)
    (A : PubCPAAdversary (Fin ℓ → Bool) PK (Fin ℓ → C) R) :
    PubCPAAdversary Bool PK C (R × ℕ × (Fin ℓ → Rnd)) where
  coins := A.coins.bind fun r => (Bitwise.coordinate ℓ).bind fun j =>
    (Bitwise.piPMF fun _ => ρ).map fun rs => (r, j, rs)
  choose pk ω :=
    (Bitwise.bitAt (A.choose pk ω.1).1 ω.2.1, Bitwise.bitAt (A.choose pk ω.1).2 ω.2.1)
  guess pk c ω := A.guess pk (fun i => if (i : ℕ) = ω.2.1 then c else
    encR pk (if (i : ℕ) < ω.2.1 then (A.choose pk ω.1).2 i else (A.choose pk ω.1).1 i)
      (ω.2.2 i)) ω.1

/-- **Bitwise encryption preserves CPA security with an ℓ-factor loss.** The scheme
`bitwiseScheme (E n) (ℓ n)` encrypts each bit independently under the same public key. For every
word adversary `A`, its CPA advantage is at most `ℓ n` times that of
`directBitwiseReduction (encR n) (ρ n) A` against the single-bit scheme.

Encryption is represented by an algorithm `encR` and a coin law `ρ` independent of the key and
message. For the asymptotic consequence, word lengths are eventually polynomially bounded, and the
admissible class of single-bit adversary families contains the direct reductions of all admissible
word adversary families; then CPA security of the single-bit scheme against the admissible
single-bit adversaries implies CPA security of the bitwise scheme against the admissible word
adversaries. Adversary and encryption coin types are nonempty.

Source: S. Goldwasser and S. Micali, "Probabilistic Encryption", Journal of Computer and System
Sciences 28(2), 1984; J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd edition,
CRC Press, 2020, the hybrid argument extending single-bit public-key encryption to messages. -/
theorem_wanted pubCPASecure_bitwiseScheme_direct {PK SK C Rnd R : ℕ → Type*}
    [∀ n, Nonempty (R n)] [∀ n, Nonempty (Rnd n)]
    (E : (n : ℕ) → PKEScheme Bool (PK n) (SK n) (C n)) (ℓ : ℕ → ℕ)
    (encR : (n : ℕ) → PK n → Bool → Rnd n → C n) (ρ : (n : ℕ) → PMF (Rnd n))
    (hE : ∀ n pk m, (E n).enc pk m = (ρ n).map (encR n pk m))
    (AdmA : ((n : ℕ) → PubCPAAdversary (Fin (ℓ n) → Bool) (PK n) (Fin (ℓ n) → C n) (R n)) → Prop)
    (AdmB : ((n : ℕ) → PubCPAAdversary Bool (PK n) (C n) (R n × ℕ × (Fin (ℓ n) → Rnd n))) →
      Prop) :
    (∀ n (A : PubCPAAdversary (Fin (ℓ n) → Bool) (PK n) (Fin (ℓ n) → C n) (R n)),
      pubCpaAdvantage (bitwiseScheme (E n) (ℓ n)) A ≤
        (ℓ n : ℝ) * pubCpaAdvantage (E n) (directBitwiseReduction (encR n) (ρ n) A)) ∧
    ((∃ d N : ℕ, ∀ n, N ≤ n → ℓ n ≤ n ^ d) →
      (∀ A, AdmA A → AdmB fun n => directBitwiseReduction (encR n) (ρ n) (A n)) →
      PubCPASecure E (fun n => R n × ℕ × (Fin (ℓ n) → Rnd n)) AdmB →
      PubCPASecure (fun n => bitwiseScheme (E n) (ℓ n)) R AdmA)

end Cslib.Crypto.PublicKey

end
