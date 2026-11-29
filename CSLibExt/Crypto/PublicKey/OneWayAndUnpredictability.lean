/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.PKEWithCoins

/-!
# One-way and unpredictable public-key encryption

One-wayness refers to recovery of the sampled message, not to guessing a challenge bit or
finding encryption coins. At each security parameter the message space is finite and nonempty
with decidable equality. Efficiency is specified by the caller's admissible adversary class,
as in `Framework.PubCPASecure`.

Concrete unpredictability bounds every ciphertext mass under every honestly generated key pair
and every message. For a scheme with a fixed finite nonempty coin space sampled uniformly,
this is `PKEWithCoins.GammaSpread` at the threshold `2 ^ (-γ)`. Strong unpredictability uses
one negligible bound for all public keys, even outside the key generator's support, and all
messages and non-error ciphertexts. No decryption correctness is assumed by these predicates.

## References

* Eiichiro Fujisaki and Tatsuaki Okamoto, *Secure Integration of Asymmetric and Symmetric
  Encryption Schemes*, Journal of Cryptology 26(1), pp. 80–101 (2013), Definitions 5.1 (pp. 87–88)
  and 5.2 (p. 88). Definition 5.1 compares the guess with the decryption, which equals the sampled
  message under perfect correctness.
* Dennis Hofheinz, Kathrin Hövelmanns and Eike Kiltz, *A Modular Analysis of the Fujisaki-Okamoto
  Transformation*, Theory of Cryptography (TCC 2017), Part I, LNCS 10677, pp. 341–371 (2017),
  Section 2.1, p. 349 (spreadness).
* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
  Attack Game 12.6 and Definition 12.5 (p. 495), and Section 21.4.1 (p. 872).
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey

open Framework (AsymptoticallySecure NegligibleAdv PKEScheme winProb)
open Cslib.Probability.PMF (uniformOfFintype)

section OneWay

variable {M PK SK C : ℕ → Type*} [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)]
  [∀ n, DecidableEq (M n)]

/-- **One-way public-key encryption.** At size `n`, sample a key pair from `S n`, a message
uniformly from the finite nonempty `M n`, and an encryption of that message. Given only the
public key and ciphertext, the randomized adversary `A n` returns a guess (or `none`, which
loses). Success is equality with the sampled message, using decidable message equality.
Every adversary family in `Admissible` must have negligible success probability. Use the intended
PPT class for computational one-wayness; no complexity restriction is built in and an empty
class gives a vacuous property. See Boneh and Shoup, Attack Game 12.6 and Definition 12.5,
p. 495, and Fujisaki and Okamoto, Definition 5.1, pp. 87–88 (which tests the decryption instead
of the sampled message, agreeing on correctly decrypted challenges). -/
def IsOneWay (S : (n : ℕ) → PKEScheme (M n) (PK n) (SK n) (C n))
    (Admissible : ((n : ℕ) → PK n → C n → PMF (Option (M n))) → Prop) : Prop :=
  AsymptoticallySecure (fun n A => winProb <| (S n).gen.bind fun kp =>
    (uniformOfFintype (M n)).bind fun m =>
      ((S n).enc kp.1 m).bind fun c => (A kp.1 c).map fun guess => decide (guess = some m))
    Admissible

/-- **One-wayness in terms of key generation and encryption.** With finite nonempty message
spaces and decidable message equality, a family built from `gen`, `enc` and `dec` is one-way
exactly when each admissible adversary's success in the displayed sampling experiment is
negligible. The experiment does not use `dec`. -/
theorem isOneWay_mk_iff (gen : (n : ℕ) → PMF (PK n × SK n))
    (enc : (n : ℕ) → PK n → M n → PMF (C n)) (dec : (n : ℕ) → SK n → C n → Option (M n))
    (Admissible : ((n : ℕ) → PK n → C n → PMF (Option (M n))) → Prop) :
    IsOneWay (fun n => ⟨gen n, enc n, dec n⟩) Admissible ↔
      ∀ A, Admissible A → NegligibleAdv fun n => winProb <| (gen n).bind fun kp =>
        (uniformOfFintype (M n)).bind fun m =>
          (enc n kp.1 m).bind fun c => (A n kp.1 c).map fun guess => decide (guess = some m) :=
  Iff.rfl

end OneWay

section Unpredictability

variable {M PK SK C : Type*}

/-- **ε-unpredictability.** For every key pair in the support of key generation, every
message, and every ciphertext, the probability of producing that ciphertext is at most `ε`.
The bound is pointwise, not averaged over keys or messages; if `M` is empty it is vacuous.
See Fujisaki and Okamoto, Definition 5.2, p. 88, in its ciphertext-mass form. -/
def IsUnpredictable (S : PKEScheme M PK SK C) (ε : ℝ) : Prop :=
  ∀ kp ∈ S.gen.support, ∀ m c, (S.enc kp.1 m c).toReal ≤ ε

/-- **Unpredictability for a fixed key pair.** If key generation always returns `kp`, the
probability bound need only be checked for each message and ciphertext at `kp.1`. -/
theorem isUnpredictable_pure_key_iff (kp : PK × SK) (enc : PK → M → PMF C)
    (dec : SK → C → Option M) (ε : ℝ) :
    IsUnpredictable ⟨PMF.pure kp, enc, dec⟩ ε ↔ ∀ m c, (enc kp.1 m c).toReal ≤ ε := by
  simp [IsUnpredictable, PMF.support_pure]

/-- **Unpredictability and spreadness.** For a scheme using uniform coins from a fixed finite
nonempty space `R`, `2 ^ (-γ)`-unpredictability (real exponent) of its induced probabilistic
scheme is equivalent to `γ`-spreadness. See Hofheinz, Hövelmanns and Kiltz, Section 2.1, p. 349,
and Fujisaki and Okamoto, Definition 5.2, p. 88. -/
theorem isUnpredictable_iff_gammaSpread {R : Type*} [Fintype R] [Nonempty R]
    (S : PKEWithCoins M PK SK C R) (γ : ℝ) :
    IsUnpredictable S.toPKEScheme ((2 : ℝ) ^ (-γ)) ↔ S.GammaSpread γ :=
  Iff.rfl

end Unpredictability

section StrongUnpredictability

variable {M PK SK C : ℕ → Type*}

/-- **Strong unpredictability.** One negligible real bound `ε n` bounds the probability of
`some c` for every size `n`, every public key (including malformed ones), every message and
every `c : C n`. This is the unconditional mass of `some c`, not the mass conditional on
successful encryption. The encryption error `none` is not bounded, independently of whether
decryption succeeds. Sizes with no messages or no non-error ciphertexts impose no mass bounds.
See Boneh and Shoup, Section 21.4.1, p. 872. -/
def IsStronglyUnpredictable (S : (n : ℕ) → PKEScheme (M n) (PK n) (SK n) (Option (C n))) : Prop :=
  ∃ ε : ℕ → ℝ, NegligibleAdv ε ∧ ∀ n pk m c, ((S n).enc pk m (some c)).toReal ≤ ε n

/-- **Strong unpredictability in terms of encryption.** For schemes built from `gen`, `enc`
and `dec`, strong unpredictability is exactly the existence of a single negligible bound on
the non-error output masses of `enc` at all sizes, public keys, messages and non-error
ciphertexts. Neither `gen` nor `dec` is used in this condition. -/
theorem isStronglyUnpredictable_mk_iff (gen : (n : ℕ) → PMF (PK n × SK n))
    (enc : (n : ℕ) → PK n → M n → PMF (Option (C n)))
    (dec : (n : ℕ) → SK n → Option (C n) → Option (M n)) :
    IsStronglyUnpredictable (fun n => ⟨gen n, enc n, dec n⟩) ↔
      ∃ ε : ℕ → ℝ, NegligibleAdv ε ∧ ∀ n pk m c, (enc n pk m (some c)).toReal ≤ ε n :=
  Iff.rfl

end StrongUnpredictability

end Cslib.Crypto.PublicKey
