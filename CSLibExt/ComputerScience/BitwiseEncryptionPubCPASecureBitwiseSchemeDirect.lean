/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.BitwiseEncryption

/-!
# Bitwise encryption preserves CPA security with an ℓ-factor loss

At each security parameter `n`, let `E n` be a single-bit public-key scheme with encryption
algorithm `encR n` and a coin law `ρ n` independent of the key and message: for every public key
`pk` and bit `m`, `(E n).enc pk m = (ρ n).map (encR n pk m)`. For words of length `ℓ n`, the scheme
encrypts the bits independently under one public key. Every word adversary `A` has CPA advantage at
most `ℓ n` times that of `directBitwiseReduction (encR n) (ρ n) A` against `E n`. Private helpers
define the direct hybrids and their experiments, adapting the hybrid proof in
`CSLibExt.Crypto.PublicKey.BitwiseEncryption` (`Bitwise.hybridWord`, `Bitwise.hybridExp`,
`Bitwise.pubCpaExp_bitwiseReduction` and `Bitwise.advantage_hybridExp_eq`) to the hybrid between the
two challenge words.

## Main results

* `Cslib.Crypto.PublicKey.pubCPASecure_bitwiseScheme_direct`: the concrete `ℓ`-factor bound and
  its asymptotic consequence for polynomially bounded word lengths.

## References

* S. Goldwasser and S. Micali, "Probabilistic Encryption", Journal of Computer and System
  Sciences 28(2), 1984; J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd edition,
  CRC Press, 2020, the hybrid argument extending single-bit public-key encryption to messages.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey

open Cslib.Crypto.Framework
open Cslib.Probability.PMF (uniformOfFintype)
open Bitwise

/-- The `k`-th direct hybrid of two words: first `k` bits from `m2`, rest from `m1`.
Adapts `Bitwise.hybridWord` from `CSLibExt.Crypto.PublicKey.BitwiseEncryption` to the hybrid
between the two challenge words. -/
private def directHybridWord {ℓ : ℕ} (m1 m2 : Fin ℓ → Bool) (k : ℕ) : Fin ℓ → Bool :=
  fun i => if (i : ℕ) < k then m2 i else m1 i

/-- The `0`-th direct hybrid is the first word. Adapts `Bitwise.hybridWord_zero` from
`CSLibExt.Crypto.PublicKey.BitwiseEncryption` to the hybrid between the two challenge words. -/
private theorem directHybridWord_zero {ℓ : ℕ} (m1 m2 : Fin ℓ → Bool) :
    directHybridWord m1 m2 0 = m1 := by
  funext i
  simp [directHybridWord]

/-- The `ℓ`-th direct hybrid is the second word. Adapts `Bitwise.hybridWord_length` from
`CSLibExt.Crypto.PublicKey.BitwiseEncryption` to the hybrid between the two challenge words. -/
private theorem directHybridWord_length {ℓ : ℕ} (m1 m2 : Fin ℓ → Bool) :
    directHybridWord m1 m2 ℓ = m2 := by
  funext i
  simp [directHybridWord, i.isLt]

/-- Updating the `j`-th direct hybrid at `j` with the first word's bit leaves it unchanged.
Adapts `Bitwise.update_hybridWord_self` from `CSLibExt.Crypto.PublicKey.BitwiseEncryption` to
the hybrid between the two challenge words. -/
private theorem update_directHybridWord_self {ℓ : ℕ} (m1 m2 : Fin ℓ → Bool) (j : Fin ℓ) :
    Function.update (directHybridWord m1 m2 j) j (m1 j) = directHybridWord m1 m2 j := by
  funext i
  by_cases h : i = j
  · subst h
    simp [directHybridWord]
  · rw [Function.update_of_ne h]

/-- Updating the `j`-th direct hybrid at `j` with the second word's bit gives the next hybrid.
Adapts `Bitwise.update_hybridWord_false` from `CSLibExt.Crypto.PublicKey.BitwiseEncryption` to
the hybrid between the two challenge words. -/
private theorem update_directHybridWord_succ {ℓ : ℕ} (m1 m2 : Fin ℓ → Bool) (j : Fin ℓ) :
    Function.update (directHybridWord m1 m2 j) j (m2 j) =
      directHybridWord m1 m2 (j + 1) := by
  funext i
  by_cases h : i = j
  · subst h
    simp [directHybridWord]
  · rw [Function.update_of_ne h]
    have hij : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
    have hiff : (i : ℕ) < j ↔ (i : ℕ) < j + 1 := by omega
    simp only [directHybridWord, hiff]

/-- The experiment in which `A` receives an encryption of the `k`-th direct hybrid.
Adapts `Bitwise.hybridExp` from `CSLibExt.Crypto.PublicKey.BitwiseEncryption` to the hybrid
between the two challenge words. -/
private noncomputable def directHybridExp {ℓ : ℕ} {PK SK C R : Type*}
    (S : PKEScheme Bool PK SK C)
    (A : PubCPAAdversary (Fin ℓ → Bool) PK (Fin ℓ → C) R) (k : ℕ) : PMF Bool :=
  S.gen.bind fun kp => A.coins.bind fun r =>
    ((bitwiseScheme S ℓ).enc kp.1
      (directHybridWord (A.choose kp.1 r).1 (A.choose kp.1 r).2 k)).map
      fun c => A.guess kp.1 c r

/-- The `0`-th direct hybrid experiment is the `false` CPA experiment. Adapts
`Bitwise.hybridExp_zero` from `CSLibExt.Crypto.PublicKey.BitwiseEncryption` to the hybrid between
the two challenge words. -/
private theorem directHybridExp_zero {ℓ : ℕ} {PK SK C R : Type*}
    (S : PKEScheme Bool PK SK C)
    (A : PubCPAAdversary (Fin ℓ → Bool) PK (Fin ℓ → C) R) :
    directHybridExp S A 0 = pubCpaExp (bitwiseScheme S ℓ) A false := by
  simp only [directHybridExp, directHybridWord_zero, pubCpaExp]
  rfl

/-- The `ℓ`-th direct hybrid experiment is the `true` CPA experiment. Adapts
`Bitwise.hybridExp_length` from `CSLibExt.Crypto.PublicKey.BitwiseEncryption` to the hybrid
between the two challenge words. -/
private theorem directHybridExp_length {ℓ : ℕ} {PK SK C R : Type*}
    (S : PKEScheme Bool PK SK C)
    (A : PubCPAAdversary (Fin ℓ → Bool) PK (Fin ℓ → C) R) :
    directHybridExp S A ℓ = pubCpaExp (bitwiseScheme S ℓ) A true := by
  simp only [directHybridExp, directHybridWord_length, pubCpaExp]
  rfl

/-- The direct reduction's experiment is a uniform direct hybrid: challenge bit `false` gives
hybrid `j`, challenge bit `true` gives hybrid `j + 1`. Adapts `Bitwise.pubCpaExp_bitwiseReduction`
from `CSLibExt.Crypto.PublicKey.BitwiseEncryption` to the hybrid between the two challenge words. -/
private theorem pubCpaExp_directBitwiseReduction {ℓ : ℕ} [NeZero ℓ] {PK SK C R Rnd : Type*}
    {S : PKEScheme Bool PK SK C} {encR : PK → Bool → Rnd → C} {ρ : PMF Rnd}
    (hS : ∀ pk m, S.enc pk m = ρ.map (encR pk m))
    (A : PubCPAAdversary (Fin ℓ → Bool) PK (Fin ℓ → C) R) (β : Bool) :
    pubCpaExp S (directBitwiseReduction encR ρ A) β =
      (uniformOfFintype (Fin ℓ)).bind fun j => directHybridExp S A (j + β.toNat) := by
  have key : ∀ (pk : PK) (r : R) (j : Fin ℓ),
      ((piPMF fun _ => ρ).bind fun rs =>
        (S.enc pk (pick (bitAt (A.choose pk r).1 j, bitAt (A.choose pk r).2 j) β)).map
          fun c => A.guess pk (fun i => if (i : ℕ) = j then c else
            encR pk (if (i : ℕ) < j then (A.choose pk r).2 i else (A.choose pk r).1 i)
              (rs i)) r) =
      ((bitwiseScheme S ℓ).enc pk
        (directHybridWord (A.choose pk r).1 (A.choose pk r).2 (j + β.toNat))).map
        fun c => A.guess pk c r := by
    intro pk r j
    set m1 := (A.choose pk r).1
    set m2 := (A.choose pk r).2
    set m := pick (bitAt m1 j, bitAt m2 j) β
    have hvec : ∀ (c : C) (rs : Fin ℓ → Rnd),
        (fun i : Fin ℓ => if (i : ℕ) = j then c else
          encR pk (if (i : ℕ) < j then m2 i else m1 i) (rs i)) =
          Function.update (fun i => encR pk (directHybridWord m1 m2 j i) (rs i)) j c := by
      intro c rs
      funext i
      by_cases h : i = j
      · subst h
        simp
      · have h' : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
        simp [Function.update_of_ne h, h', directHybridWord]
    have hword : Function.update (directHybridWord m1 m2 j) j m =
        directHybridWord m1 m2 (j + β.toNat) := by
      cases β
      · simp only [m, pick_false, bitAt_val, Bool.toNat_false, add_zero]
        exact update_directHybridWord_self m1 m2 j
      · simp only [m, pick_true, bitAt_val, Bool.toNat_true]
        exact update_directHybridWord_succ m1 m2 j
    simp only [hvec]
    calc ((piPMF fun _ => ρ).bind fun rs => (S.enc pk m).map fun c =>
          A.guess pk (Function.update (fun i => encR pk (directHybridWord m1 m2 j i) (rs i))
            j c) r)
        = (((piPMF fun _ : Fin ℓ => ρ).map fun rs i =>
            encR pk (directHybridWord m1 m2 j i) (rs i)).bind fun v =>
            (S.enc pk m).map fun c => Function.update v j c).map fun c => A.guess pk c r := by
          rw [PMF.bind_map, PMF.map_bind]
          congr 1
          funext rs
          rw [Function.comp_apply, PMF.map_comp]
          rfl
      _ = ((piPMF (Function.update (fun i => S.enc pk (directHybridWord m1 m2 j i)) j
            (S.enc pk m))).map fun c => A.guess pk c r) := by
          have hprod : ((piPMF fun _ : Fin ℓ => ρ).map fun rs i =>
              encR pk (directHybridWord m1 m2 j i) (rs i)) =
              piPMF fun i => S.enc pk (directHybridWord m1 m2 j i) := by
            simp only [hS]
            exact (piPMF_map (fun _ => ρ) (fun i => encR pk (directHybridWord m1 m2 j i))).symm
          rw [hprod, piPMF_update]
      _ = ((bitwiseScheme S ℓ).enc pk (directHybridWord m1 m2 (j + β.toNat))).map
            fun c => A.guess pk c r := by
          rw [← hword]
          congr 1
          change _ = piPMF fun i => S.enc pk (Function.update (directHybridWord m1 m2 j) j m i)
          congr 1
          funext i
          rw [Function.apply_update (fun _ => S.enc pk)]
  have swap : ∀ f : PK × SK → R → Fin ℓ → PMF Bool,
      (S.gen.bind fun kp => A.coins.bind fun r => (uniformOfFintype (Fin ℓ)).bind (f kp r)) =
        (uniformOfFintype (Fin ℓ)).bind fun j =>
          S.gen.bind fun kp => A.coins.bind fun r => f kp r j := by
    intro f
    calc (S.gen.bind fun kp => A.coins.bind fun r => (uniformOfFintype (Fin ℓ)).bind (f kp r))
        = S.gen.bind fun kp => (uniformOfFintype (Fin ℓ)).bind fun j =>
            A.coins.bind fun r => f kp r j := by
          congr 1
          funext kp
          exact PMF.bind_comm _ _ _
      _ = _ := PMF.bind_comm _ _ _
  simp only [pubCpaExp, directBitwiseReduction, PMF.bind_bind, PMF.bind_map,
    coordinate_of_neZero, Function.comp_def]
  simp only [key]
  exact swap _

/-- The end-to-end direct-hybrid advantage is `2ℓ` times the direct reduction's advantage.
Adapts `Bitwise.advantage_hybridExp_eq` from `CSLibExt.Crypto.PublicKey.BitwiseEncryption` to
the hybrid between the two challenge words. -/
private theorem advantage_directHybridExp_eq {ℓ : ℕ} {PK SK C R Rnd : Type*}
    {S : PKEScheme Bool PK SK C} {encR : PK → Bool → Rnd → C} {ρ : PMF Rnd}
    (hS : ∀ pk m, S.enc pk m = ρ.map (encR pk m))
    (A : PubCPAAdversary (Fin ℓ → Bool) PK (Fin ℓ → C) R) :
    advantage (directHybridExp S A 0) (directHybridExp S A ℓ) =
      2 * ℓ * pubCpaAdvantage S (directBitwiseReduction encR ρ A) := by
  rcases Nat.eq_zero_or_pos ℓ with h | h
  · subst h
    simp
  · have : NeZero ℓ := ⟨h.ne'⟩
    have hℓ : (ℓ : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    rw [pubCpaAdvantage_eq, advantage_comm (pubCpaExp _ _ true),
      pubCpaExp_directBitwiseReduction hS, pubCpaExp_directBitwiseReduction hS]
    simp only [Bool.toNat_false, Bool.toNat_true, add_zero]
    rw [advantage_hybrid_uniform (directHybridExp S A)]
    field_simp

/-- The concrete `ℓ`-factor bound for the direct reduction. -/
private theorem pubCpaAdvantage_direct_le {ℓ : ℕ} {PK SK C R Rnd : Type*}
    {S : PKEScheme Bool PK SK C} {encR : PK → Bool → Rnd → C} {ρ : PMF Rnd}
    (hS : ∀ pk m, S.enc pk m = ρ.map (encR pk m))
    (A : PubCPAAdversary (Fin ℓ → Bool) PK (Fin ℓ → C) R) :
    pubCpaAdvantage (bitwiseScheme S ℓ) A ≤
      (ℓ : ℝ) * pubCpaAdvantage S (directBitwiseReduction encR ρ A) := by
  have hAdv := advantage_directHybridExp_eq hS A
  have heq : pubCpaAdvantage (bitwiseScheme S ℓ) A =
      (ℓ : ℝ) * pubCpaAdvantage S (directBitwiseReduction encR ρ A) := by
    rw [pubCpaAdvantage_eq, ← directHybridExp_length S A, ← directHybridExp_zero S A,
      advantage_comm (directHybridExp S A ℓ), hAdv]
    ring
  exact le_of_eq heq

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
public theorem pubCPASecure_bitwiseScheme_direct {PK SK C Rnd R : ℕ → Type*}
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
      PubCPASecure (fun n => bitwiseScheme (E n) (ℓ n)) R AdmA) := by
  refine ⟨fun n A => pubCpaAdvantage_direct_le (hE n) A, ?_⟩
  rintro ⟨d, N, hℓ⟩ hadm hsec A hA
  have h := (hsec _ (hadm A hA)).mul_of_poly_bound (g := fun n => (ℓ n : ℝ)) (d := d)
    ⟨N, fun n hn => ⟨Nat.cast_nonneg _, by exact_mod_cast hℓ n hn⟩⟩
  exact h.mono fun n => pubCpaAdvantage_direct_le (hE n) (A n)

end Cslib.Crypto.PublicKey

end
