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
`Framework.PKEScheme` for the existing two-stage experiment. `Framework.pubCpaExp` fixes the
challenge bit; `Framework.pubCpaGame` samples it uniformly and checks whether the guess matches.
`Framework.pubCpaAdvantage` measures the guessing advantage. On families, apply
`Framework.PubCPASecure` to the converted schemes with the chosen admissible adversary class.

For finite nonempty message and coin spaces, `DeltaCorrect` bounds the expected error over key
pairs, maximizing over messages separately for each key pair. `GammaSpread` bounds each
ciphertext's probability for each key pair in the key generator's support and each message,
using only finiteness and nonemptiness of the coin space. The counting lemmas express both
conditions in terms of finite sets of coins.

## References

* Dennis Hofheinz, Kathrin Hövelmanns and Eike Kiltz, *A Modular Analysis of the Fujisaki-Okamoto
  Transformation*, Theory of Cryptography (TCC 2017), Part I, LNCS 10677, pp. 341–371 (2017),
  Section 2.1 (syntax, correctness and min-entropy, p. 349), Definition 2 (p. 351) and Fig. 4
  (p. 352). The model fixes a single coin space rather than allowing `R(pk)`. Unlike the paper,
  the raw scheme data does not require a finite, efficiently recognizable message space.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey

open Framework (PKEScheme)
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)

/-- **Public-key encryption with explicit coins.** Key generation is a distribution on public and
secret key pairs. Encryption maps a public key, a message and an explicit coin to a ciphertext.
Decryption maps a secret key and a ciphertext to a message or `none` (`⊥`). The raw data does not
require a finite or efficiently recognizable message space. For randomized encryption,
`toPKEScheme` samples uniformly from a fixed finite nonempty `R`.
See Hofheinz, Hövelmanns and Kiltz, Section 2.1, p. 349, with a common coin space. -/
structure PKEWithCoins (M PK SK C R : Type*) where
  /-- The distribution of the public and secret key pair. -/
  gen : PMF (PK × SK)
  /-- Deterministic encryption given the public key, message and coin. -/
  enc : PK → M → R → C
  /-- Deterministic decryption, with `none` representing rejection. -/
  dec : SK → C → Option M

namespace PKEWithCoins

variable {M PK SK C R : Type*}

section

variable (gen : PMF (PK × SK)) (enc : PK → M → R → C) (dec : SK → C → Option M)

/- Constructor projection rules for clients that do not unfold the scheme's projections. -/
theorem mk_gen : (PKEWithCoins.mk gen enc dec).gen = gen := rfl

theorem mk_enc : (PKEWithCoins.mk gen enc dec).enc = enc := rfl

theorem mk_dec : (PKEWithCoins.mk gen enc dec).dec = dec := rfl

end

variable [Fintype R] [Nonempty R]

/-- **Probabilistic encryption from explicit coins.** Keep key generation and decryption as given
and map a fresh uniform coin from the finite nonempty space `R` through encryption. This scheme
can be used in the fixed-bit left-or-right experiment (`Framework.pubCpaExp`) and the full game
(`Framework.pubCpaGame`) of Hofheinz, Hövelmanns and Kiltz, Definition 2, p. 351, and Fig. 4,
p. 352. -/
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

private theorem uniform_map_mass {A : Type*} [DecidableEq A] (f : R → A) (a : A) :
    ((uniformOfFintype R).map f a).toReal =
      ((Finset.univ.filter fun r => f r = a).card : ℝ) / Fintype.card R := by
  have hp : f ⁻¹' {a} = (Finset.univ.filter fun r => f r = a : Finset R) := by
    ext r
    simp
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, hp,
    PMF.toOuterMeasure_apply_finset]
  simp only [uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]

private theorem decryption_error_eq_coin_fraction [DecidableEq M]
    (S : PKEWithCoins M PK SK C R) (kp : PK × SK) (m : M) :
    1 - ((S.toPKEScheme.enc kp.1 m).map (S.dec kp.2) (some m)).toReal =
      ((Finset.univ.filter fun r => S.dec kp.2 (S.enc kp.1 m r) ≠ some m).card : ℝ) /
        Fintype.card R := by
  change 1 - (((uniformOfFintype R).map (S.enc kp.1 m)).map (S.dec kp.2) (some m)).toReal = _
  rw [PMF.map_comp, uniform_map_mass]
  simp only [Function.comp_apply]
  have h : ((Finset.univ.filter fun r => S.dec kp.2 (S.enc kp.1 m r) = some m).card : ℝ) +
      ((Finset.univ.filter fun r => S.dec kp.2 (S.enc kp.1 m r) ≠ some m).card : ℝ) =
      Fintype.card R := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun r => S.dec kp.2 (S.enc kp.1 m r) = some m)
  have hn : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sub_eq_iff_eq_add, ← add_div, add_comm, h, div_self hn]

/-- **Correctness by counting failing coins.** With finite nonempty message and coin spaces
and decidable message equality, δ-correctness is equivalent to a bound on the key average of
the maximum fraction of coins that cause rejection or a wrong message. The fraction for each
key pair and message counts the failing coins and divides by the size of the coin space. -/
theorem deltaCorrect_iff_coinCount [Fintype M] [Nonempty M] [DecidableEq M]
    (S : PKEWithCoins M PK SK C R) (δ : ℝ) :
    S.DeltaCorrect δ ↔
      (∑' kp, (S.gen kp).toReal * Finset.univ.sup' Finset.univ_nonempty (fun m =>
        ((Finset.univ.filter fun r => S.dec kp.2 (S.enc kp.1 m r) ≠ some m).card : ℝ) /
          Fintype.card R)) ≤ δ := by
  simp only [DeltaCorrect, decryption_error_eq_coin_fraction]

/-- **Spreadness by counting ciphertext fibers.** For finite nonempty `R` and decidable
ciphertext equality, γ-spreadness is equivalent to requiring that at most a `2 ^ (-γ)` fraction
of the coins encrypt to each ciphertext, separately for each supported key pair and message. -/
theorem gammaSpread_iff_coinCount [DecidableEq C] (S : PKEWithCoins M PK SK C R) (γ : ℝ) :
    S.GammaSpread γ ↔ ∀ kp ∈ S.gen.support, ∀ m c,
      ((Finset.univ.filter fun r => S.enc kp.1 m r = c).card : ℝ) / Fintype.card R ≤
        (2 : ℝ) ^ (-γ) := by
  simp only [GammaSpread, toPKEScheme, uniform_map_mass]

end PKEWithCoins

end Cslib.Crypto.PublicKey
