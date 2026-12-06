/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.KEMDEMPublicKey

/-!
# KEM–DEM hybrid security and public-key visibility
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.KEM

open Cslib.Crypto.Framework
open Cslib.Probability.PMF (uniformOfFintype)

universe u

/-- **KEM–DEM hybrid encryption requires public-key-visible KEM security.**
A secure KEM and a one-time secure DEM give IND-CPA-secure hybrid encryption, with
advantage at most twice a KEM reduction's advantage plus the DEM reduction's advantage.
The KEM game supplies the public key, encapsulation and candidate key. The DEM reduction
makes no encryption queries. Efficiency is represented by admissible adversary families
closed under both KEM reductions and the DEM reduction.

Key spaces are finite and nonempty, DEM keys are uniform, and DEM encryption uses an
explicit independent coin distribution. Message and adversary coin types are nonempty.
Advantages use the guessing convention, whose maximum is `1 / 2`.

Removing the public key invalidates the implication: `pkKeyKEM` generates uniform `pk`,
sets `sk = pk`, and encapsulates `K = pk` with empty encapsulation `()`. Every adversary
ignoring `pk` has advantage zero, but decrypting the hybrid ciphertext under `pk` has
advantage `1 / 2` for any correct DEM and two distinct messages. The finite-group one-time
pad supplies a one-time secure DEM, while the corresponding hybrid family is insecure.

Sources: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6
(2023), Exercise 11.9 and Section 2.2.2; J. Katz and Y. Lindell, *Introduction to Modern
Cryptography*, CRC Press (2020). Exercise 11.9 omits `pk` in its KEM game; the counterexample
records the correction needed for its hybrid-security bound. The recorded proposition is
already proved by `hybrid_cpa_needs_public_key`. -/
theorem_wanted hybridCPANeedsPublicKey :
    (∀ {K PK SK E M C Rho R : ℕ → Type u} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
        [∀ n, Nonempty (M n)] [∀ n, Nonempty (R n)]
        (S : (n : ℕ) → KEMScheme (K n) (PK n) (SK n) (E n))
        (D : (n : ℕ) → SymmEncScheme (M n) (K n) (C n))
        (encR : (n : ℕ) → K n → M n → Rho n → C n) (ρ : (n : ℕ) → PMF (Rho n)),
        (∀ n, (D n).gen = uniformOfFintype (K n)) →
        (∀ n k m, (D n).enc k m = (ρ n).map (encR n k m)) →
        (∀ n (A : PubCPAAdversary (M n) (PK n) (E n × C n) (R n)),
          (demReduction (S n) A).QueryBounded 0 ∧ ∃ b : Bool,
            pubCpaAdvantage (hybrid (S n) (D n)) A ≤
              2 * kemAdvantage (S n) (kemReduction (encR n) (ρ n) A b) +
                cpaAdvantage (D n) (demReduction (S n) A)) ∧
        ∀ (AdmA : ((n : ℕ) → PubCPAAdversary (M n) (PK n) (E n × C n) (R n)) → Prop)
          (AdmK : ((n : ℕ) → KEMAdversary (PK n) (E n) (K n) (R n × Rho n)) → Prop)
          (AdmD : ((n : ℕ) → CPAAdversary (M n) (C n) (PK n × E n × R n)) → Prop),
          (∀ A, AdmA A → ∀ b, AdmK fun n => kemReduction (encR n) (ρ n) (A n) b) →
          (∀ A, AdmA A → AdmD fun n => demReduction (S n) (A n)) →
          AsymptoticallySecure (fun n B => kemAdvantage (S n) B) AdmK →
          AsymptoticallySecure (fun n B => cpaAdvantage (D n) B)
            (fun B => AdmD B ∧ ∀ n, (B n).QueryBounded 0) →
          PubCPASecure (fun n => hybrid (S n) (D n)) R AdmA) ∧
    (∀ (K R : Type u) [Fintype K] [Nonempty K] (B : KEMAdversary K Unit K R),
      B.IgnoresPK → kemAdvantage (pkKeyKEM K) B = 0) ∧
    (∀ {K M C R : Type u} [Fintype K] [Nonempty K] [DecidableEq M] (D : SymmEncScheme M K C),
      D.gen = uniformOfFintype K → D.Correct → ∀ {m₀ m₁ : M}, m₀ ≠ m₁ → ∀ μ : PMF R,
        pubCpaAdvantage (hybrid (pkKeyKEM K) D) (pkDecryptAdversary D m₀ m₁ μ) = 1 / 2) ∧
    ∀ (G : ℕ → Type u) [∀ n, Group (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)],
      (∀ n, (otpDEM (G n)).gen = uniformOfFintype (G n)) ∧
      (∀ n (k m : G n), (otpDEM (G n)).enc k m = (uniformOfFintype Unit).map fun _ => k * m) ∧
      (∀ (Rk : ℕ → Type u) (AdmK : ((n : ℕ) → KEMAdversary (G n) Unit (G n) (Rk n)) → Prop),
        AsymptoticallySecure (fun n B => kemAdvantage (pkKeyKEM (G n)) B)
          (fun B => AdmK B ∧ ∀ n, (B n).IgnoresPK)) ∧
      (∀ (Rd : ℕ → Type u) (AdmD : ((n : ℕ) → CPAAdversary (G n) (G n) (Rd n)) → Prop),
        AsymptoticallySecure (fun n B => cpaAdvantage (otpDEM (G n)) B)
          (fun B => AdmD B ∧ ∀ n, (B n).QueryBounded 0)) ∧
      ∀ (R : ℕ → Type u) [∀ n, Nonempty (R n)]
        (AdmA : ((n : ℕ) → PubCPAAdversary (G n) (G n) (Unit × G n) (R n)) → Prop)
        (m₀ m₁ : (n : ℕ) → G n) (μ : (n : ℕ) → PMF (R n)), (∀ n, m₀ n ≠ m₁ n) →
        AdmA (fun n => pkDecryptAdversary (otpDEM (G n)) (m₀ n) (m₁ n) (μ n)) →
        ¬ PubCPASecure (fun n => hybrid (pkKeyKEM (G n)) (otpDEM (G n))) R AdmA

end Cslib.Crypto.PublicKey.KEM

end
