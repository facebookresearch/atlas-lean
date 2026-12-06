/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.KEMFromPKECCA

@[expose] public section

namespace Cslib.Crypto.PublicKey.KEM

open Cslib.Crypto.Framework

/-- **CCA-secure key encapsulation from CCA-secure public-key encryption.** Embed the
bitstring key space `Fin ℓ → Bool` into the message space of a public-key scheme `S` by `ι`.
The KEM `KEMScheme.ofPKE S ι` samples a uniform key `k`, outputs `(k, E(pk, ι k))`, and
uses decryption followed by decoding through `ι` for decapsulation, rejecting messages
outside its image. For every KEM CCA adversary `A`, a bound `ε` on the public-key CCA
advantage of `A.toPubCCA ι` gives a bound `2 * ε` on the KEM distinguishing advantage.
Thus CCA security transfers; setting `ε` to the reduction's advantage gives the stated
factor-of-two bound. Here public-key advantage uses the bit-guessing convention, while
KEM distinguishing advantage compares the real-key and independent-uniform-key worlds.

The reduction samples two independent uniform keys `k₀, k₁`, challenges on `(ι k₀, ι k₁)`,
gives `k₀` to `A`, and forwards decapsulation queries to its decryption oracle, decoding
answers through `ι`. Both oracles reject the challenge ciphertext. The finite, nonempty
key space required for uniform sampling is supplied by the bitstring type, even for `ℓ = 0`.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023, Exercises 11.9(e) and 12.5(f); advantage conventions follow Section 2.2.5.1. -/
theorem_wanted kemCcaAdvantage_le_ofPKE {M PK SK C R : Type*} [DecidableEq C]
    (ℓ : ℕ) (S : PKEScheme M PK SK C) (ι : (Fin ℓ → Bool) ↪ M)
    (A : KEMCCAAdversary PK C (Fin ℓ → Bool) R) {ε : ℝ}
    (hCCA : pubCcaAdvantage S (A.toPubCCA ι) ≤ ε) :
    advantage (kemCcaExp (KEMScheme.ofPKE S ι) A true)
      (kemCcaExp (KEMScheme.ofPKE S ι) A false) ≤ 2 * ε

end Cslib.Crypto.PublicKey.KEM

end
