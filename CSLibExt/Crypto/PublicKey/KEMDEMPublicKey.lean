/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.KEM
public import CSLibExt.Crypto.Framework.Asymptotic
public import CSLibExt.Crypto.Framework.CpaPureStages

/-!
# KEM–DEM hybrid encryption and the public key in the KEM experiment

`pubCpaAdvantage_hybrid_le` (`CSLibExt.Crypto.PublicKey.KEM`) bounds the CPA advantage of a
public-key adversary `A` against KEM–DEM hybrid encryption by the KEM advantages of two
reductions `kemReduction encR ρ A b` and the DEM advantage of `demReduction S A`, which makes no
encryption queries. The KEM reductions run `A`, so they use the public key. This file states the
bound with the KEM advantage counted twice, its asymptotic form, and a KEM showing that the
public key cannot be taken away from the KEM adversary.

* `exists_pubCpaAdvantage_hybrid_le_two_mul`: for one of the two KEM reductions `B`, the CPA
  advantage of `A` is at most `2 * kemAdvantage S B + cpaAdvantage D (demReduction S A)`.
* `pubCPASecure_hybrid`: for families of KEMs and of DEMs with uniform keys and encryption on
  explicit coins, if the KEMs are secure against a class of adversary families that contains both
  KEM reductions of every admissible family against the hybrid schemes, and the DEMs are secure
  against the families of adversaries making no encryption queries in a class that contains the
  DEM reductions of those families, the hybrid schemes are CPA secure against the admissible
  families (`PubCPASecure`).
* `KEMAdversary.IgnoresPK`: a KEM adversary whose guess does not depend on the public key. The
  KEM experiment `kemGame` with such an adversary is the experiment in which the distinguisher
  sees only the encapsulation and the key, as in the semantic-security game for KEMs of Boneh
  and Shoup, Exercise 11.9.
* `pkKeyKEM K`: the public key `pk` is uniform in `K`, the secret key is `pk`, and encapsulation
  returns the key `pk` with the empty encapsulation `()`.
  `kemAdvantage_pkKeyKEM_of_ignoresPK`: every adversary that ignores the public key has advantage
  `0` against it. `pubCpaAdvantage_hybrid_pkKeyKEM_pkDecryptAdversary`: for every correct DEM
  with uniform keys and two distinct messages, `pkDecryptAdversary`, which decrypts under the
  public key, has advantage `1/2` against the hybrid scheme.
* `cpaAdvantage_otpDEM_of_queryBounded_zero`: the one-time-pad DEM `otpDEM G` has advantage `0`
  against every adversary that makes no encryption queries.
  `not_pubCPASecure_hybrid_pkKeyKEM_otpDEM`: with it, the hybrid schemes of `pkKeyKEM` are not
  CPA secure against any class containing a family of decrypting adversaries.
* `hybrid_cpa_needs_public_key` collects these statements.

Advantages are guessing advantages `|Pr[b' = b] - 1/2|` (`guessAdvantage`), half the
distinguishing advantages `|Pr[W₀] - Pr[W₁]|` of Boneh and Shoup, so the linear bounds read the
same in both conventions, and `1/2` is the largest guessing advantage. Efficiency is modelled by
classes of admissible adversary families, and the reductions and the decrypting adversary are
explicit.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6 (2023),
  Exercise 11.9 (KEMs, their semantic security, hybrid encryption and the bound of part (b)) and
  Section 2.2.2, Attack Game 2.1 (semantic security of a cipher).
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.KEM

open Cslib.Crypto.Framework Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability.PMF (uniformOfFintype)

universe u

/-! ### Distinguishers that ignore the public key -/

/-- **A KEM adversary that ignores the public key.** Its guess is the same function of the
encapsulation, the candidate key and its coins for every public key.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6,
Exercise 11.9 (p. 460): in its semantic-security game for KEMs, the challenger sends the
adversary the key `k_b` and the encapsulation `c_kem`, and not the public key. -/
def KEMAdversary.IgnoresPK {PK E K R : Type*} (B : KEMAdversary PK E K R) : Prop :=
  ∀ pk pk' : PK, B.guess pk = B.guess pk'

/-! ### The KEM whose key is its public key -/

/-- **The KEM whose key is its public key.** Key generation draws a uniform public key `pk` in
the finite nonempty type `K` and takes `pk` as the secret key; encapsulation under `pk` returns
the key `pk` with the empty encapsulation `()`; decapsulation returns the secret key.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6,
Exercise 11.9 (p. 460), for the notion of a KEM; the book does not give this KEM. -/
noncomputable def pkKeyKEM (K : Type*) [Fintype K] [Nonempty K] : KEMScheme K K K Unit where
  gen := (uniformOfFintype K).map fun k => (k, k)
  encaps pk := PMF.pure (pk, ())
  decaps sk _ := some sk

section PkKey

variable {K R : Type*} [Fintype K] [Nonempty K]

-- `pkKeyKEM K` is correct: decapsulation returns the secret key, which is the encapsulated key.
theorem pkKeyKEM_correct : (pkKeyKEM K).Correct := by
  intro kp hkp ke hke
  simp only [pkKeyKEM, PMF.support_map, Set.mem_image, PMF.mem_support_pure_iff] at hkp hke
  obtain ⟨k, -, rfl⟩ := hkp
  subst hke
  rfl

-- In both KEM experiments of `pkKeyKEM K`, an adversary that ignores the public key sees a
-- uniform key and the empty encapsulation.
theorem kemExp_pkKeyKEM_of_ignoresPK {B : KEMAdversary K Unit K R} (hB : B.IgnoresPK)
    (b : Bool) :
    kemExp (pkKeyKEM K) B b =
      B.coins.bind fun r => (uniformOfFintype K).map fun k => B.guess k () k r := by
  cases b
  · simp only [kemExp, pkKeyKEM, challengeKey, Bool.false_eq_true, ite_false, PMF.bind_map,
      Function.comp_def, PMF.pure_bind, PMF.pure_map]
    rw [PMF.bind_comm]
    simp only [← PMF.bind_pure_comp, Function.comp_def]
  · have h : ∀ k k' r, B.guess k () k' r = B.guess k' () k' r := fun k k' r => by
      rw [hB k k']
    simp only [kemExp, pkKeyKEM, challengeKey, ite_true, h, PMF.bind_const]

-- Every KEM adversary that ignores the public key has advantage `0` against `pkKeyKEM K`.
theorem kemAdvantage_pkKeyKEM_of_ignoresPK {B : KEMAdversary K Unit K R} (hB : B.IgnoresPK) :
    kemAdvantage (pkKeyKEM K) B = 0 := by
  rw [kemAdvantage_eq, kemExp_pkKeyKEM_of_ignoresPK hB, kemExp_pkKeyKEM_of_ignoresPK hB,
    advantage_self, zero_div]

end PkKey

/-! ### Decrypting under the public key -/

/-- **The adversary that decrypts under the public key.** For a DEM `D` with keys in `K`, the
public-key adversary with public keys in `K` and ciphertexts in `Unit × C` that draws its coins
from `μ`, challenges with the messages `(m₀, m₁)` and, on the public key `pk` and a ciphertext
`(e, c)`, guesses `1` exactly when `D` decrypts `c` under the key `pk` to `m₁`.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6,
Attack Game 11.1 (p. 436), the semantic-security game of public-key encryption, whose adversary
receives the public key, and Exercise 11.9 (p. 461), the hybrid scheme it attacks; the book does
not give this adversary. -/
def pkDecryptAdversary {M K C R : Type*} [DecidableEq M] (D : SymmEncScheme M K C) (m₀ m₁ : M)
    (μ : PMF R) : PubCPAAdversary M K (Unit × C) R where
  coins := μ
  choose _ _ := (m₀, m₁)
  guess pk c _ := decide (D.dec pk c.2 = some m₁)

section Decrypt

variable {M K C R : Type*} [Fintype K] [Nonempty K] [DecidableEq M]

-- A `PMF.map` that is constant on the support is a point mass.
private theorem map_eq_pure_of_forall_mem_support {α β : Type*} {p : PMF α} {f : α → β} {b : β}
    (h : ∀ a ∈ p.support, f a = b) : p.map f = PMF.pure b := by
  rw [← PMF.bind_pure_comp, ← PMF.bindOnSupport_eq_bind]
  calc (p.bindOnSupport fun a _ => (PMF.pure ∘ f) a)
      = p.bindOnSupport fun _ _ => PMF.pure b := by
        congr 1
        funext a ha
        simp only [Function.comp_apply, h a ha]
    _ = PMF.pure b := by rw [PMF.bindOnSupport_eq_bind, PMF.bind_const]

-- With a correct DEM with uniform keys and distinct messages, the decrypting adversary always
-- outputs the challenge bit.
theorem pubCpaExp_hybrid_pkKeyKEM_pkDecryptAdversary {D : SymmEncScheme M K C}
    (hgen : D.gen = uniformOfFintype K) (hD : D.Correct) {m₀ m₁ : M} (hm : m₀ ≠ m₁) (μ : PMF R)
    (b : Bool) :
    pubCpaExp (hybrid (pkKeyKEM K) D) (pkDecryptAdversary D m₀ m₁ μ) b = PMF.pure b := by
  have hdec : ∀ k, ∀ c ∈ (D.enc k (pick (m₀, m₁) b)).support,
      decide (D.dec k c = some m₁) = b := by
    intro k c hc
    have hk : k ∈ D.gen.support := by
      rw [hgen, PMF.mem_support_iff, Cslib.Probability.PMF.uniformOfFintype_apply]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    rw [hD k hk _ c hc]
    cases b <;> simp [hm]
  simp only [pubCpaExp, hybrid, pkKeyKEM, pkDecryptAdversary, PMF.bind_map, PMF.pure_bind,
    PMF.map_comp, Function.comp_def]
  simp only [map_eq_pure_of_forall_mem_support (hdec _), PMF.bind_const]

-- With a correct DEM with uniform keys and distinct messages, the decrypting adversary has CPA
-- advantage `1/2` against the hybrid scheme: it wins with probability `1`.
theorem pubCpaAdvantage_hybrid_pkKeyKEM_pkDecryptAdversary {D : SymmEncScheme M K C}
    (hgen : D.gen = uniformOfFintype K) (hD : D.Correct) {m₀ m₁ : M} (hm : m₀ ≠ m₁)
    (μ : PMF R) :
    pubCpaAdvantage (hybrid (pkKeyKEM K) D) (pkDecryptAdversary D m₀ m₁ μ) = 1 / 2 := by
  rw [pubCpaAdvantage_eq, pubCpaExp_hybrid_pkKeyKEM_pkDecryptAdversary hgen hD hm,
    pubCpaExp_hybrid_pkKeyKEM_pkDecryptAdversary hgen hD hm, advantage]
  simp

end Decrypt

/-! ### The one-time pad is one-time secure -/

-- Every adversary that makes no encryption queries has advantage `0` against the one-time-pad
-- DEM: every message has the uniform ciphertext distribution.
theorem cpaAdvantage_otpDEM_of_queryBounded_zero {G R : Type*} [Group G] [Fintype G]
    {B : CPAAdversary G G R} (hB : B.QueryBounded 0) : cpaAdvantage (otpDEM G) B = 0 :=
  cpaAdvantage_eq_zero_of_equal_admissible_ciphertext_laws_of_queryBounded_zero (otpDEM G) B
    (fun _ _ => True) hB (fun _ _ _ _ => trivial) fun m₀ m₁ _ =>
      ((SymmEncScheme.ofEncScheme_ciphertextDist _ m₀).trans
        (groupOTP_ciphertextDist_eq_uniform G m₀)).trans
          ((SymmEncScheme.ofEncScheme_ciphertextDist _ m₁).trans
            (groupOTP_ciphertextDist_eq_uniform G m₁)).symm

/-! ### Security of hybrid encryption -/

section Hybrid

variable {M K PK SK E C Rho R : Type*} [Fintype K] [Nonempty K]

-- The bound of `pubCpaAdvantage_hybrid_le` with the larger of the two KEM advantages counted
-- twice.
theorem exists_pubCpaAdvantage_hybrid_le_two_mul (S : KEMScheme K PK SK E)
    {D : SymmEncScheme M K C} (hgen : D.gen = uniformOfFintype K) {encR : K → M → Rho → C}
    {ρ : PMF Rho} (hD : ∀ k m, D.enc k m = ρ.map (encR k m))
    (A : PubCPAAdversary M PK (E × C) R) :
    ∃ b : Bool, pubCpaAdvantage (hybrid S D) A ≤
      2 * kemAdvantage S (kemReduction encR ρ A b) + cpaAdvantage D (demReduction S A) := by
  have h := pubCpaAdvantage_hybrid_le S hgen hD A
  by_cases hle : kemAdvantage S (kemReduction encR ρ A true) ≤
      kemAdvantage S (kemReduction encR ρ A false)
  · exact ⟨false, by linarith⟩
  · exact ⟨true, by linarith⟩

end Hybrid

section Asymptotic

-- The asymptotic form of `pubCpaAdvantage_hybrid_le`: KEM security against a class containing
-- the KEM reductions, and one-time DEM security against a class containing the DEM reductions,
-- give CPA security of the hybrid schemes.
theorem pubCPASecure_hybrid {K PK SK E M C Rho R : ℕ → Type*} [∀ n, Fintype (K n)]
    [∀ n, Nonempty (K n)] [∀ n, Nonempty (M n)] [∀ n, Nonempty (R n)]
    (S : (n : ℕ) → KEMScheme (K n) (PK n) (SK n) (E n))
    {D : (n : ℕ) → SymmEncScheme (M n) (K n) (C n)}
    (hgen : ∀ n, (D n).gen = uniformOfFintype (K n)) {encR : (n : ℕ) → K n → M n → Rho n → C n}
    {ρ : (n : ℕ) → PMF (Rho n)} (hD : ∀ n k m, (D n).enc k m = (ρ n).map (encR n k m))
    (AdmA : ((n : ℕ) → PubCPAAdversary (M n) (PK n) (E n × C n) (R n)) → Prop)
    (AdmK : ((n : ℕ) → KEMAdversary (PK n) (E n) (K n) (R n × Rho n)) → Prop)
    (AdmD : ((n : ℕ) → CPAAdversary (M n) (C n) (PK n × E n × R n)) → Prop)
    (hredK : ∀ A, AdmA A → ∀ b, AdmK fun n => kemReduction (encR n) (ρ n) (A n) b)
    (hredD : ∀ A, AdmA A → AdmD fun n => demReduction (S n) (A n))
    (hK : AsymptoticallySecure (fun n B => kemAdvantage (S n) B) AdmK)
    (hDsec : AsymptoticallySecure (fun n B => cpaAdvantage (D n) B)
      fun B => AdmD B ∧ ∀ n, (B n).QueryBounded 0) :
    PubCPASecure (fun n => hybrid (S n) (D n)) R AdmA := fun A hA =>
  (((hK _ (hredK A hA true)).add (hK _ (hredK A hA false))).add
    (hDsec _ ⟨hredD A hA, fun n => demReduction_queryBounded (S n) (A n)⟩)).mono fun n =>
      pubCpaAdvantage_hybrid_le (S n) (hgen n) (hD n) (A n)

-- The KEMs `pkKeyKEM (K n)` are secure against every class of families of adversaries that
-- ignore the public key.
theorem asymptoticallySecure_pkKeyKEM {K Rk : ℕ → Type*} [∀ n, Fintype (K n)]
    [∀ n, Nonempty (K n)] (AdmK : ((n : ℕ) → KEMAdversary (K n) Unit (K n) (Rk n)) → Prop) :
    AsymptoticallySecure (fun n B => kemAdvantage (pkKeyKEM (K n)) B)
      fun B => AdmK B ∧ ∀ n, (B n).IgnoresPK := fun _ hB =>
  negligibleAdv_zero.mono fun n => (kemAdvantage_pkKeyKEM_of_ignoresPK (hB.2 n)).le

-- The one-time pads `otpDEM (G n)` are secure against every class of families of adversaries
-- that make no encryption queries.
theorem asymptoticallySecure_otpDEM {G Rd : ℕ → Type*} [∀ n, Group (G n)] [∀ n, Fintype (G n)]
    (AdmD : ((n : ℕ) → CPAAdversary (G n) (G n) (Rd n)) → Prop) :
    AsymptoticallySecure (fun n B => cpaAdvantage (otpDEM (G n)) B)
      fun B => AdmD B ∧ ∀ n, (B n).QueryBounded 0 := fun _ hB =>
  negligibleAdv_zero.mono fun n => (cpaAdvantage_otpDEM_of_queryBounded_zero (hB.2 n)).le

-- The hybrid schemes of `pkKeyKEM` and the one-time pad are not CPA secure against any class
-- containing a family of decrypting adversaries.
theorem not_pubCPASecure_hybrid_pkKeyKEM_otpDEM {G R : ℕ → Type*} [∀ n, Group (G n)]
    [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)] [∀ n, Nonempty (R n)]
    (AdmA : ((n : ℕ) → PubCPAAdversary (G n) (G n) (Unit × G n) (R n)) → Prop)
    {m₀ m₁ : (n : ℕ) → G n} (hm : ∀ n, m₀ n ≠ m₁ n) (μ : (n : ℕ) → PMF (R n))
    (hA : AdmA fun n => pkDecryptAdversary (otpDEM (G n)) (m₀ n) (m₁ n) (μ n)) :
    ¬ PubCPASecure (fun n => hybrid (pkKeyKEM (G n)) (otpDEM (G n))) R AdmA := fun h =>
  not_negligibleAdv_const (δ := 1 / 2) (by norm_num) <| (h _ hA).mono fun n =>
    (pubCpaAdvantage_hybrid_pkKeyKEM_pkDecryptAdversary rfl (otpDEM_correct (G n)) (hm n)
      (μ n)).ge

end Asymptotic

/-! ### The statement -/

/-- **KEM–DEM hybrid encryption needs KEM security against distinguishers that see the public key.**

All types are in one universe. Advantages are guessing advantages `|Pr[b' = b] - 1/2|`, half the
distinguishing advantages `|Pr[W₀] - Pr[W₁]|` of Boneh and Shoup, so the bounds read the same in
both conventions: `kemAdvantage` in the KEM experiment `kemGame`, in which the adversary sees the
public key, the encapsulation and either the encapsulated key (`b = 0`) or a uniform key
(`b = 1`); `cpaAdvantage` in the CPA experiment of a DEM, which is one-time security for an
adversary that makes no encryption queries (`CPAAdversary.QueryBounded 0`); and
`pubCpaAdvantage` in the public-key CPA experiment. `hybrid S D` encrypts `m` as `(e, c)`, where
`S` encapsulates a key `k` as `e` and `c` is the encryption of `m` under `k` by the DEM `D`.

1. Let `S n` be KEMs with finite nonempty key types `K n`, and `D n` DEMs with keys in `K n`,
   uniform key generation, and encryption `(D n).enc k m` that draws a coin from `ρ n` and
   outputs `encR n k m` of it. The message types `M n` and the coin types `R n` of the
   adversaries against `hybrid (S n) (D n)` are nonempty.
   * For every `n` and every such adversary `A`, the DEM adversary `demReduction (S n) A` makes
     no encryption queries, and for one of the two KEM adversaries
     `B = kemReduction (encR n) (ρ n) A b`, with `b` a bit, the CPA advantage
     `pubCpaAdvantage (hybrid (S n) (D n)) A` is at most `2 * kemAdvantage (S n) B` plus
     `cpaAdvantage (D n) (demReduction (S n) A)`.
     `B` runs `A` on the public key and on the encapsulation paired with a DEM encryption,
     under the candidate key, of the message that `A` chooses for the bit `b`;
     `demReduction (S n) A` runs key generation and encapsulation itself and pairs its challenge
     ciphertext with the encapsulation.
   * Let `AdmA`, `AdmK` and `AdmD` be classes of families of adversaries against the hybrid
     schemes, the KEMs and the DEMs such that, for every family `A` in `AdmA`, the families
     `n ↦ kemReduction (encR n) (ρ n) (A n) b` are in `AdmK` for both bits `b` and the family
     `n ↦ demReduction (S n) (A n)` is in `AdmD`. If every family in `AdmK` has negligible KEM
     advantage (`AsymptoticallySecure`), and every family in `AdmD` of adversaries that make no
     encryption queries has negligible DEM advantage, then the hybrid schemes are CPA secure
     against `AdmA` (`PubCPASecure`).
2. For a finite nonempty type `K`, every KEM adversary that ignores the public key
   (`KEMAdversary.IgnoresPK`) has KEM advantage `0` against `pkKeyKEM K`, whose public key `pk`
   is uniform in `K`, whose secret key is `pk`, and whose encapsulation is the key `pk` with the
   empty encapsulation `()`.
3. For every DEM `D` with keys in a finite nonempty type `K`, uniform key generation and perfect
   correctness (`SymmEncScheme.Correct`), whose messages have decidable equality, for every two
   messages `m₀ ≠ m₁` and every coin distribution `μ`, the adversary
   `pkDecryptAdversary D m₀ m₁ μ`, which decrypts the DEM part of the challenge under the public
   key, has CPA advantage `1/2`, the largest possible, against `hybrid (pkKeyKEM K) D`.
4. Let `G n` be finite groups with decidable equality. The one-time pads `otpDEM (G n)` have
   uniform key generation, and their encryption of `m` under `k` is the image of the uniform
   distribution on `Unit` under the constant map to `k * m`, of the form item 1 asks for. The
   KEMs `pkKeyKEM (G n)` are secure against every class of families of adversaries that ignore
   the public key, and the one-time pads against every class of families of adversaries that make
   no encryption queries: their advantages are negligible. Yet for all nonempty coin types `R n`,
   the hybrid schemes `hybrid (pkKeyKEM (G n)) (otpDEM (G n))` are not CPA secure against any
   class that contains a family of decrypting adversaries
   `pkDecryptAdversary (otpDEM (G n)) (m₀ n) (m₁ n) (μ n)` with `m₀ n ≠ m₁ n` for every `n`.

The statement has no running-time clause: efficiency is modelled by the admissible classes, and
the reductions and decrypting adversaries are explicit.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6,
Exercise 11.9 (pp. 460–461), which defines KEMs, their semantic security, and the hybrid scheme,
and asks in part (b) for the bound `SSadv[A, E] ≤ 2 · SSadv[B_kem, E_kem] + SSadv[B_s, E_s]` with
adversaries `B_kem` and `B_s` that are elementary wrappers around `A`. Its semantic-security game
for KEMs sends the adversary only `(k_b, c_kem)`, without the public key: for that game, items 2–4
show that part (b) fails as printed, so the exercise supports item 1 only for the definitions and
the form of the bound. The semantic security of a cipher is that of Attack Game 2.1
(Section 2.2.2), in which the key is uniform. -/
theorem hybrid_cpa_needs_public_key :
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
        ¬ PubCPASecure (fun n => hybrid (pkKeyKEM (G n)) (otpDEM (G n))) R AdmA :=
  ⟨fun S _ _ _ hgen hD => ⟨fun n A => ⟨demReduction_queryBounded (S n) A,
      exists_pubCpaAdvantage_hybrid_le_two_mul (S n) (hgen n) (hD n) A⟩,
    fun AdmA AdmK AdmD hredK hredD hK hDsec =>
      pubCPASecure_hybrid S hgen hD AdmA AdmK AdmD hredK hredD hK hDsec⟩,
    fun _ _ _ _ _ hB => kemAdvantage_pkKeyKEM_of_ignoresPK hB,
    fun _ hgen hD _ _ hm μ => pubCpaAdvantage_hybrid_pkKeyKEM_pkDecryptAdversary hgen hD hm μ,
    fun _ _ _ _ => ⟨fun _ => rfl, fun _ _ _ => (PMF.map_const _ _).symm,
      fun _ AdmK => asymptoticallySecure_pkKeyKEM AdmK,
      fun _ AdmD => asymptoticallySecure_otpDEM AdmD,
      fun _ _ AdmA _ _ μ hm hA => not_pubCPASecure_hybrid_pkKeyKEM_otpDEM AdmA hm μ hA⟩⟩

end Cslib.Crypto.PublicKey.KEM
