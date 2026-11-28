/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Public-key encryption with explicit coins

`PKEWithCoins` keeps encryption deterministic given the coins. For the fixed finite nonempty
coin space in this model, `toPKEScheme` samples those coins uniformly and gives a
`Framework.PKEScheme` for the existing two-stage `Framework.pubCpaExp` and
`Framework.pubCpaAdvantage`. On families, apply `Framework.PubCPASecure` to the converted schemes
with the chosen admissible adversary class.

For finite nonempty message and coin spaces, `DeltaCorrect` bounds the expected error over key
pairs, maximizing over messages separately for each key pair. `GammaSpread` bounds each
ciphertext's probability for each key pair in the key generator's support and each message,
using only finiteness and nonemptiness of the coin space.

## References

* Dennis Hofheinz, Kathrin Hövelmanns and Eike Kiltz, *A Modular Analysis of the Fujisaki-Okamoto
  Transformation*, Theory of Cryptography (TCC 2017), Part I, LNCS 10677, pp. 341–371 (2017),
  Section 2.1 (syntax, correctness and min-entropy, p. 349), Definition 2 (p. 351) and Fig. 4
  (p. 352). The model fixes a single coin space rather than allowing `R(pk)` and does not impose
  any computational bounds on the scheme algorithms.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey

open Framework (PKEScheme)
open Cslib.Probability.PMF (uniformOfFintype)

/-- **Public-key encryption with explicit coins.** Key generation is a distribution on public and
secret key pairs. Encryption maps a public key, a message and an explicit coin to a ciphertext.
Decryption maps a secret key and a ciphertext to a message or `none` (`⊥`). The raw data does not
require finiteness; randomized encryption samples uniformly from a fixed finite nonempty `R` via
`toPKEScheme`. See Hofheinz, Hövelmanns and Kiltz, Section 2.1, p. 349, with a common coin space. -/
structure PKEWithCoins (M PK SK C R : Type*) where
  /-- The distribution of the public and secret key pair. -/
  gen : PMF (PK × SK)
  /-- Deterministic encryption given the public key, message and coin. -/
  enc : PK → M → R → C
  /-- Deterministic decryption, with `none` representing rejection. -/
  dec : SK → C → Option M

namespace PKEWithCoins

variable {M PK SK C R : Type*} [Fintype R] [Nonempty R]

/-- **Probabilistic encryption from explicit coins.** Keep key generation and decryption as given
and map a fresh uniform coin from the finite nonempty space `R` through encryption. This scheme
can be used in the existing left-or-right experiment (`Framework.pubCpaExp`), as in Hofheinz,
Hövelmanns and Kiltz, Definition 2, p. 351, and Fig. 4, p. 352. -/
noncomputable def toPKEScheme (S : PKEWithCoins M PK SK C R) : PKEScheme M PK SK C where
  gen := S.gen
  enc pk m := (uniformOfFintype R).map (S.enc pk m)
  dec := S.dec

open scoped BigOperators

/-- **δ-correctness.** For finite nonempty message and coin spaces, maximize over messages the
probability (over a uniform coin) of decrypting to something other than `some m`, including both
rejection and a wrong message. The expectation of this maximum over key generation must be at
most the real threshold `δ`. The maximum is taken anew for every key pair, before averaging.
The error probability is computed as one minus the mass of `some m` after decryption.
See Hofheinz, Hövelmanns and Kiltz, Section 2.1, p. 349 (standard-model correctness). -/
noncomputable def DeltaCorrect [Fintype M] [Nonempty M] (S : PKEWithCoins M PK SK C R)
    (δ : ℝ) : Prop :=
  (∑' kp, (S.gen kp).toReal * Finset.univ.sup' Finset.univ_nonempty (fun m =>
    1 - ((S.toPKEScheme.enc kp.1 m).map (S.dec kp.2) (some m)).toReal)) ≤ δ

/-- **γ-spreadness.** For each key pair of positive key-generation probability, each message and
each ciphertext, the probability (over a uniform coin in the finite nonempty space `R`) of
producing that ciphertext is at most `2 ^ (-γ)` with real exponent `-γ`. There is no averaging
over keys or messages. See Hofheinz, Hövelmanns and Kiltz, Section 2.1, p. 349 (min-entropy). -/
noncomputable def GammaSpread (S : PKEWithCoins M PK SK C R) (γ : ℝ) : Prop :=
  ∀ kp ∈ S.gen.support, ∀ m c, (S.toPKEScheme.enc kp.1 m c).toReal ≤ (2 : ℝ) ^ (-γ)

end PKEWithCoins

end Cslib.Crypto.PublicKey
