/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.BitwiseEncryption

@[expose] public section

namespace Cslib.Crypto.PublicKey

open Cslib.Crypto.Framework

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
`bitwiseScheme (E n) (ℓ n)` encrypts each bit independently under the same public key.
For every word adversary `A`, its CPA advantage is at most `ℓ n` times that of
`directBitwiseReduction (encR n) (ρ n) A` against the single-bit scheme. Hybrid `j` encrypts
the first `j` bits of the second challenge word and the remaining bits of the first word;
the reduction embeds its challenge at a uniformly chosen position. Empty words have zero
advantage, and the reduction challenges on `false` twice.

Encryption is represented by an algorithm `encR` and a coin law `ρ` independent of the key
and message. For the asymptotic consequence, word lengths are eventually polynomially bounded,
and the admissible class of single-bit adversary families contains the direct reductions of
all admissible word adversary families. Nonempty adversary and encryption coin types are the
standard conditions for the framework's security predicate. Taking the admissible classes to
be probabilistic polynomial-time adversaries gives the usual computational CPA-security claim.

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
