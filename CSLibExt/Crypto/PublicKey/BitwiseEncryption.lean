/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Negligible

/-!
# Bit-by-bit encryption of words

Let `S` be a public-key encryption scheme (`PKEScheme`) with message space `Bool`. The scheme
`bitwiseScheme S ℓ` encrypts a word `x : Fin ℓ → Bool` by encrypting each of its bits with `S`,
independently and under the same public key, and decrypts coordinatewise.
`bitwiseScheme_correct`: it is perfectly correct when `S` is.

**Security.** A CPA adversary `A` against the word scheme sees the public key, chooses two
words and guesses which one the challenge ciphertext encrypts (`PubCPAAdversary`,
`pubCpaAdvantage`). The `j`-th hybrid of a word replaces its first `j` bits by zeros (`false`).
For each of `A`'s two words `b`, the reduction `bitwiseReduction encR ρ A b` against `S` draws
`A`'s coins, a coordinate `j < ℓ` uniformly at random and a coin for every coordinate, encrypts
the bits of the `j`-th hybrid of word `b` itself at every coordinate other than `j`, puts its
challenge ciphertext, an encryption of bit `j` of word `b` or of `false` according to its
challenge bit, at coordinate `j`, and outputs `A`'s guess.
* `Bitwise.pubCpaExp_bitwiseReduction`: for `ℓ ≠ 0`, the reduction's experiment with challenge
  bit `false` (respectively `true`) is the experiment on the `j`-th (respectively `(j + 1)`-th)
  hybrid, for a uniform coordinate `j < ℓ`.
* `Bitwise.advantage_hybridExp_eq`: averaging over `j` (`advantage_hybrid_uniform`), the
  advantage between word `b` and the all-zero word is exactly `2 ℓ` times the CPA advantage of
  the reduction on word `b`.
* `pubCpaAdvantage_bitwiseScheme_le_add`: by the hybrid argument from one word through the
  all-zero word to the other (`advantage_le_sum`), `A`'s advantage is at most `ℓ` times the sum
  of the advantages of the two reductions; `exists_pubCpaAdvantage_bitwiseScheme_le`: it is at
  most `2 ℓ` times the advantage of one of them.
* `pubCPASecure_bitwiseScheme` states this bound for a family of schemes indexed by the
  security parameter, and its consequence: the word schemes are CPA secure (`PubCPASecure`)
  when the bit schemes are.

**Hypotheses.** The reduction encrypts by itself, so the security statements assume that
encryption is an algorithm on explicit coins: `S.enc pk m = ρ.map (encR pk m)` for one coin
distribution `ρ`, which does not depend on `pk` or `m` (this holds by definition for
`PKEWithCoins.toPKEScheme`). `pubCPASecure_bitwiseScheme` also assumes nonempty adversary and
encryption coin types, as `PubCPASecure` needs, and its asymptotic clause assumes word lengths
with `ℓ n ≤ n ^ d` for some `d` and all large `n`, and that the admissible class of adversaries
against the bit schemes contains the reductions of every admissible family against the word
schemes, for both words. The statements give no running time: there is no cost model, and the
running time of the reduction is reflected only in its explicit construction, which runs `A` on
the same coins and evaluates `encR` at the coordinates other than `j`. For `ℓ = 0` there is no
coordinate: the reduction challenges with `false` twice, and both sides of the bound are `0`.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6 (2023),
  Section 11.3.2, Theorem 11.1 and its proof (pp. 439–440): semantic security implies security
  for several messages encrypted under one public key, by a hybrid argument whose reduction
  picks the hybrid index at random and encrypts the other messages itself.
* C. Gentry, *Fully Homomorphic Encryption Using Ideal Lattices*, Proceedings of the
  Forty-First Annual ACM Symposium on Theory of Computing (STOC 2009), pp. 169–178: key
  generation of the leveled scheme encrypts the `ℓ` plaintext elements of a secret key one by one,
  and the reduction of Theorem 4 loses the factor `ℓ (d + 1)` (p. 171).
* C. Gentry, *A Fully Homomorphic Encryption Scheme*, PhD thesis, Stanford University, 2009,
  p. 9 (encrypted secret-key bits are indistinguishable from encryptions of `0` by a standard
  hybrid argument) and the proof of Theorem 4.2.3 (pp. 50–51).
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey

open Cslib.Crypto.Framework
open Cslib.Probability.PMF (uniformOfFintype)

namespace Bitwise

universe u

variable {α : Type u}

-- The independent product of `ℓ` distributions: coordinate `i` is drawn from `p i`. This and the
-- other helpers below have no docstring, and so no page of their own.
@[nolint docBlame]
noncomputable def piPMF : {ℓ : ℕ} → (Fin ℓ → PMF α) → PMF (Fin ℓ → α)
  | 0, _ => PMF.pure Fin.elim0
  | n + 1, p => (p 0).bind fun a =>
    (piPMF (Fin.tail p)).map fun xs => (Fin.cons a xs : Fin (n + 1) → α)

theorem piPMF_succ {n : ℕ} (p : Fin (n + 1) → PMF α) :
    piPMF p = (p 0).bind fun a =>
      (piPMF (Fin.tail p)).map fun xs => (Fin.cons a xs : Fin (n + 1) → α) := rfl

-- The product of point masses is the point mass at the tuple.
theorem piPMF_pure : ∀ {ℓ : ℕ} (xs : Fin ℓ → α), (piPMF fun i => PMF.pure (xs i)) = PMF.pure xs
  | 0, xs => by
    change PMF.pure _ = _
    congr 1
    funext i
    exact i.elim0
  | n + 1, xs => by
    rw [piPMF_succ, PMF.pure_bind]
    change (piPMF fun i => PMF.pure (Fin.tail xs i)).map _ = _
    rw [piPMF_pure, PMF.pure_map, Fin.cons_self_tail]

-- Mapping each coordinate's distribution maps the product coordinatewise.
theorem piPMF_map {β : Type*} : ∀ {ℓ : ℕ} (p : Fin ℓ → PMF α) (f : Fin ℓ → α → β),
    piPMF (fun i => (p i).map (f i)) = (piPMF p).map fun xs i => f i (xs i)
  | 0, p, f => by
    change PMF.pure _ = (PMF.pure _).map _
    rw [PMF.pure_map]
    congr 1
    funext i
    exact i.elim0
  | n + 1, p, f => by
    rw [piPMF_succ, piPMF_succ]
    change ((p 0).map (f 0)).bind (fun a =>
      (piPMF fun i => (Fin.tail p i).map (Fin.tail f i)).map
        fun xs => (Fin.cons a xs : Fin (n + 1) → β)) = _
    rw [piPMF_map (Fin.tail p) (Fin.tail f), PMF.bind_map, PMF.map_bind]
    congr 1
    funext a
    rw [Function.comp_apply, PMF.map_comp, PMF.map_comp]
    congr 1
    funext xs i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.tail]

-- Resampling one coordinate: replacing the law of coordinate `j` by `q` is the same as drawing
-- the whole product and then overwriting coordinate `j` with an independent draw from `q`.
theorem piPMF_update : ∀ {ℓ : ℕ} (p : Fin ℓ → PMF α) (j : Fin ℓ) (q : PMF α),
    piPMF (Function.update p j q) =
      (piPMF p).bind fun xs => q.map fun c => Function.update xs j c
  | 0, _, j, _ => j.elim0
  | n + 1, p, j, q => by
    induction j using Fin.cases with
    | zero =>
      rw [piPMF_succ, piPMF_succ, Function.update_self, Fin.tail_update_zero, PMF.bind_bind]
      simp only [PMF.bind_map, Function.comp_def, Fin.update_cons_zero, PMF.bind_const]
      simp only [← PMF.bind_pure_comp, Function.comp_def]
      exact PMF.bind_comm _ _ _
    | succ j =>
      rw [piPMF_succ, piPMF_succ, Function.update_of_ne (Fin.succ_ne_zero j).symm,
        Fin.tail_update_succ, piPMF_update (Fin.tail p) j q, PMF.bind_bind]
      congr 1
      funext a
      rw [PMF.map_bind, PMF.bind_map]
      congr 1
      funext xs
      rw [Function.comp_apply, PMF.map_comp]
      simp only [Function.comp_def, Fin.cons_update]

-- A tuple can be drawn exactly when each coordinate can.
theorem mem_support_piPMF : ∀ {ℓ : ℕ} (p : Fin ℓ → PMF α) (xs : Fin ℓ → α),
    xs ∈ (piPMF p).support ↔ ∀ i, xs i ∈ (p i).support
  | 0, p, xs => by
    change xs ∈ (PMF.pure _).support ↔ _
    simp only [PMF.support_pure, Set.mem_singleton_iff, IsEmpty.forall_iff, iff_true]
    exact Subsingleton.elim _ _
  | n + 1, p, xs => by
    rw [piPMF_succ, PMF.mem_support_bind_iff]
    simp only [PMF.mem_support_map_iff]
    constructor
    · rintro ⟨a, ha, ys, hys, rfl⟩ i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using ha
      · simpa [Fin.tail] using (mem_support_piPMF (Fin.tail p) ys).1 hys i
    · intro h
      exact ⟨xs 0, h 0, Fin.tail xs, (mem_support_piPMF _ _).2 fun i => h i.succ,
        Fin.cons_self_tail xs⟩

-- The `j`-th hybrid of a word: its first `j` bits are replaced by zeros (`false`).
@[nolint docBlame]
def hybridWord {ℓ : ℕ} (x : Fin ℓ → Bool) (j : ℕ) : Fin ℓ → Bool :=
  fun i => if (i : ℕ) < j then false else x i

theorem hybridWord_zero {ℓ : ℕ} (x : Fin ℓ → Bool) : hybridWord x 0 = x := by
  funext i
  simp [hybridWord]

theorem hybridWord_length {ℓ : ℕ} (x : Fin ℓ → Bool) : hybridWord x ℓ = fun _ => false := by
  funext i
  simp [hybridWord, i.isLt]

-- Bit `j` of a word, and `false` past its end.
@[nolint docBlame]
def bitAt {ℓ : ℕ} (x : Fin ℓ → Bool) (j : ℕ) : Bool :=
  if h : j < ℓ then x ⟨j, h⟩ else false

theorem bitAt_val {ℓ : ℕ} (x : Fin ℓ → Bool) (j : Fin ℓ) : bitAt x j = x j := by
  simp [bitAt]

theorem update_hybridWord_self {ℓ : ℕ} (x : Fin ℓ → Bool) (j : Fin ℓ) :
    Function.update (hybridWord x j) j (x j) = hybridWord x j := by
  funext i
  by_cases h : i = j
  · subst h
    simp [hybridWord]
  · rw [Function.update_of_ne h]

theorem update_hybridWord_false {ℓ : ℕ} (x : Fin ℓ → Bool) (j : Fin ℓ) :
    Function.update (hybridWord x j) j false = hybridWord x (j + 1) := by
  funext i
  by_cases h : i = j
  · subst h
    simp [hybridWord]
  · rw [Function.update_of_ne h]
    have hij : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
    have hiff : (i : ℕ) < j ↔ (i : ℕ) < j + 1 := by omega
    simp only [hybridWord, hiff]

-- The coordinate at which the reduction puts its challenge: uniform on `{0, …, ℓ - 1}`, and `0`
-- when the words are empty.
@[nolint docBlame]
noncomputable def coordinate (ℓ : ℕ) : PMF ℕ :=
  if h : ℓ = 0 then PMF.pure 0 else
    haveI : NeZero ℓ := ⟨h⟩
    (uniformOfFintype (Fin ℓ)).map Fin.val

theorem coordinate_of_neZero (ℓ : ℕ) [NeZero ℓ] :
    coordinate ℓ = (uniformOfFintype (Fin ℓ)).map Fin.val := by
  simp [coordinate, NeZero.ne ℓ]

end Bitwise

open Bitwise

variable {PK SK C : Type*}

/-- **Bit-by-bit encryption of words.** For a public-key scheme `S` with message space `Bool`
and a word length `ℓ`, the scheme with messages `Fin ℓ → Bool` and ciphertexts `Fin ℓ → C`. Key
generation is that of `S`. A word is encrypted by encrypting each of its bits with `S`,
independently and under the same public key. A ciphertext is decrypted coordinatewise with `S`,
and rejected when some coordinate is rejected.

Source: C. Gentry, *A Fully Homomorphic Encryption Scheme*, PhD thesis, Stanford University,
2009, proof of Theorem 4.2.3 (p. 50), the scheme that encrypts by invoking the underlying
encryption once for each plaintext element and concatenating the results. -/
noncomputable def bitwiseScheme (S : PKEScheme Bool PK SK C) (ℓ : ℕ) :
    PKEScheme (Fin ℓ → Bool) PK SK (Fin ℓ → C) where
  gen := S.gen
  enc pk x := piPMF fun i => S.enc pk (x i)
  dec sk c :=
    if h : ∀ i, (S.dec sk (c i)).isSome then some fun i => (S.dec sk (c i)).get (h i) else none

-- Bit-by-bit encryption of a perfectly correct scheme is perfectly correct.
theorem bitwiseScheme_correct {S : PKEScheme Bool PK SK C} (hS : S.Correct) (ℓ : ℕ) :
    (bitwiseScheme S ℓ).Correct := by
  intro kp hkp x c hc
  have hdec : ∀ i, S.dec kp.2 (c i) = some (x i) := fun i =>
    hS kp hkp (x i) (c i) ((mem_support_piPMF _ c).1 hc i)
  simp [bitwiseScheme, hdec]

-- The reduction on word `b` of `A`'s two words: it draws `A`'s coins `r`, a coordinate `j`
-- (`coordinate ℓ`) and a coin of `ρ` for each coordinate, challenges with bit `j` of the word
-- and `false`, encrypts with `encR` the bits of the `j`-th hybrid of the word at every
-- coordinate other than `j`, puts its challenge ciphertext at coordinate `j`, and outputs
-- `A`'s guess. It has no docstring, and so no page of its own: the docstring of
-- `pubCPASecure_bitwiseScheme` states it.
@[nolint docBlame]
noncomputable def bitwiseReduction {ℓ : ℕ} {R Rnd : Type*} (encR : PK → Bool → Rnd → C)
    (ρ : PMF Rnd) (A : PubCPAAdversary (Fin ℓ → Bool) PK (Fin ℓ → C) R) (b : Bool) :
    PubCPAAdversary Bool PK C (R × ℕ × (Fin ℓ → Rnd)) where
  coins := A.coins.bind fun r => (coordinate ℓ).bind fun j =>
    (piPMF fun _ => ρ).map fun ρs => (r, j, ρs)
  choose pk ω := (bitAt (pick (A.choose pk ω.1) b) ω.2.1, false)
  guess pk c ω := A.guess pk (fun i => if (i : ℕ) = ω.2.1 then c else
    encR pk (hybridWord (pick (A.choose pk ω.1) b) ω.2.1 i) (ω.2.2 i)) ω.1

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

namespace Bitwise

variable {ℓ : ℕ} {R Rnd : Type*}

-- The experiment in which `A` receives an encryption of the `k`-th hybrid of its word `b`.
@[nolint docBlame]
noncomputable def hybridExp (S : PKEScheme Bool PK SK C)
    (A : PubCPAAdversary (Fin ℓ → Bool) PK (Fin ℓ → C) R) (b : Bool) (k : ℕ) : PMF Bool :=
  S.gen.bind fun kp => A.coins.bind fun r =>
    ((bitwiseScheme S ℓ).enc kp.1 (hybridWord (pick (A.choose kp.1 r) b) k)).map
      fun c => A.guess kp.1 c r

theorem hybridExp_zero (S : PKEScheme Bool PK SK C)
    (A : PubCPAAdversary (Fin ℓ → Bool) PK (Fin ℓ → C) R) (b : Bool) :
    hybridExp S A b 0 = pubCpaExp (bitwiseScheme S ℓ) A b := by
  simp only [hybridExp, hybridWord_zero, pubCpaExp]
  rfl

-- The last hybrid encrypts the all-zero word, whichever word it starts from.
theorem hybridExp_length (S : PKEScheme Bool PK SK C)
    (A : PubCPAAdversary (Fin ℓ → Bool) PK (Fin ℓ → C) R) (b b' : Bool) :
    hybridExp S A b ℓ = hybridExp S A b' ℓ := by
  simp only [hybridExp, hybridWord_length]

-- The challenge ciphertext of the reduction completes its own encryptions to an encryption of
-- the `j`-th hybrid (challenge bit `false`) or of the `(j + 1)`-th (challenge bit `true`).
theorem pubCpaExp_bitwiseReduction [NeZero ℓ] {S : PKEScheme Bool PK SK C}
    {encR : PK → Bool → Rnd → C} {ρ : PMF Rnd} (hS : ∀ pk m, S.enc pk m = ρ.map (encR pk m))
    (A : PubCPAAdversary (Fin ℓ → Bool) PK (Fin ℓ → C) R) (b β : Bool) :
    pubCpaExp S (bitwiseReduction encR ρ A b) β =
      (uniformOfFintype (Fin ℓ)).bind fun j => hybridExp S A b (j + β.toNat) := by
  have key : ∀ (pk : PK) (r : R) (j : Fin ℓ),
      ((piPMF fun _ => ρ).bind fun ρs =>
        (S.enc pk (pick (bitAt (pick (A.choose pk r) b) j, false) β)).map fun c =>
          A.guess pk (fun i => if (i : ℕ) = j then c else
            encR pk (hybridWord (pick (A.choose pk r) b) j i) (ρs i)) r) =
      ((bitwiseScheme S ℓ).enc pk (hybridWord (pick (A.choose pk r) b) (j + β.toNat))).map
        fun c => A.guess pk c r := by
    intro pk r j
    set x := pick (A.choose pk r) b
    set w := hybridWord x j
    set m := pick (bitAt x j, false) β
    have hvec : ∀ (c : C) (ρs : Fin ℓ → Rnd),
        (fun i : Fin ℓ => if (i : ℕ) = j then c else encR pk (w i) (ρs i)) =
          Function.update (fun i => encR pk (w i) (ρs i)) j c := by
      intro c ρs
      funext i
      by_cases h : i = j
      · subst h
        simp
      · have h' : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
        simp [Function.update_of_ne h, h']
    have hword : Function.update w j m = hybridWord x (j + β.toNat) := by
      cases β
      · simp only [m, pick_false, bitAt_val, Bool.toNat_false, add_zero]
        exact update_hybridWord_self x j
      · simp only [m, pick_true, Bool.toNat_true]
        exact update_hybridWord_false x j
    simp only [hvec]
    calc ((piPMF fun _ => ρ).bind fun ρs => (S.enc pk m).map fun c =>
          A.guess pk (Function.update (fun i => encR pk (w i) (ρs i)) j c) r)
        = (((piPMF fun _ => ρ).map fun ρs i => encR pk (w i) (ρs i)).bind fun v =>
            (S.enc pk m).map fun c => Function.update v j c).map fun c => A.guess pk c r := by
          rw [PMF.bind_map, PMF.map_bind]
          congr 1
          funext ρs
          rw [Function.comp_apply, PMF.map_comp]
          rfl
      _ = ((piPMF (Function.update (fun i => S.enc pk (w i)) j (S.enc pk m))).map
            fun c => A.guess pk c r) := by
          have hprod : ((piPMF fun _ : Fin ℓ => ρ).map fun ρs i => encR pk (w i) (ρs i)) =
              piPMF fun i => S.enc pk (w i) := by
            simp only [hS]
            exact (piPMF_map (fun _ => ρ) (fun i => encR pk (w i))).symm
          rw [hprod, piPMF_update]
      _ = ((bitwiseScheme S ℓ).enc pk (hybridWord x (j + β.toNat))).map
            fun c => A.guess pk c r := by
          rw [← hword]
          congr 1
          change _ = piPMF fun i => S.enc pk (Function.update w j m i)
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
  simp only [pubCpaExp, bitwiseReduction, PMF.bind_bind, PMF.bind_map, coordinate_of_neZero,
    Function.comp_def]
  simp only [key]
  exact swap _

-- Averaging over the random coordinate: the end-to-end advantage between word `b` and the
-- all-zero word is exactly `2 ℓ` times the CPA advantage of the reduction on word `b`.
theorem advantage_hybridExp_eq {S : PKEScheme Bool PK SK C} {encR : PK → Bool → Rnd → C}
    {ρ : PMF Rnd} (hS : ∀ pk m, S.enc pk m = ρ.map (encR pk m))
    (A : PubCPAAdversary (Fin ℓ → Bool) PK (Fin ℓ → C) R) (b : Bool) :
    advantage (hybridExp S A b 0) (hybridExp S A b ℓ) =
      2 * ℓ * pubCpaAdvantage S (bitwiseReduction encR ρ A b) := by
  rcases Nat.eq_zero_or_pos ℓ with h | h
  · subst h
    simp
  · have : NeZero ℓ := ⟨h.ne'⟩
    have hℓ : (ℓ : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    rw [pubCpaAdvantage_eq, advantage_comm (pubCpaExp _ _ true), pubCpaExp_bitwiseReduction hS,
      pubCpaExp_bitwiseReduction hS]
    simp only [Bool.toNat_false, Bool.toNat_true, add_zero]
    rw [advantage_hybrid_uniform (hybridExp S A b)]
    field_simp

end Bitwise

-- The concrete bound, summed over both words: the hybrid argument from word `true` through the
-- all-zero word to word `false`.
theorem pubCpaAdvantage_bitwiseScheme_le_add {ℓ : ℕ} {R Rnd : Type*}
    {S : PKEScheme Bool PK SK C} {encR : PK → Bool → Rnd → C} {ρ : PMF Rnd}
    (hS : ∀ pk m, S.enc pk m = ρ.map (encR pk m))
    (A : PubCPAAdversary (Fin ℓ → Bool) PK (Fin ℓ → C) R) :
    pubCpaAdvantage (bitwiseScheme S ℓ) A ≤
      ℓ * (pubCpaAdvantage S (bitwiseReduction encR ρ A true) +
        pubCpaAdvantage S (bitwiseReduction encR ρ A false)) := by
  let H : ℕ → PMF Bool := fun k =>
    if k = 0 then hybridExp S A true 0 else if k = 1 then hybridExp S A true ℓ
    else hybridExp S A false 0
  have hsum := advantage_le_sum H 2
  simp only [H, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_ne_zero,
    OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_true, ite_false, Nat.reduceAdd] at hsum
  rw [advantage_hybridExp_eq hS A true, hybridExp_length S A true false,
    advantage_comm (hybridExp S A false ℓ), advantage_hybridExp_eq hS A false] at hsum
  rw [pubCpaAdvantage_eq, ← hybridExp_zero, ← hybridExp_zero]
  linarith

-- The concrete bound for one of the two reductions.
theorem exists_pubCpaAdvantage_bitwiseScheme_le {ℓ : ℕ} {R Rnd : Type*}
    {S : PKEScheme Bool PK SK C} {encR : PK → Bool → Rnd → C} {ρ : PMF Rnd}
    (hS : ∀ pk m, S.enc pk m = ρ.map (encR pk m))
    (A : PubCPAAdversary (Fin ℓ → Bool) PK (Fin ℓ → C) R) :
    ∃ b : Bool, pubCpaAdvantage (bitwiseScheme S ℓ) A ≤
      2 * ℓ * pubCpaAdvantage S (bitwiseReduction encR ρ A b) := by
  have h := pubCpaAdvantage_bitwiseScheme_le_add hS A
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  by_cases hb : pubCpaAdvantage S (bitwiseReduction encR ρ A false) ≤
      pubCpaAdvantage S (bitwiseReduction encR ρ A true)
  · exact ⟨true, by nlinarith⟩
  · exact ⟨false, by nlinarith⟩

/-- **Bit-by-bit encryption of words is IND-CPA secure.** For each security parameter `n`, let
`E n` be a public-key scheme with message space `Bool` whose encryption `(E n).enc pk m` draws a
coin from `ρ n` and outputs `encR n pk m` of it, and let `bitwiseScheme (E n) (ℓ n)` encrypt
words of length `ℓ n` bit by bit under one public key. The coin types `R n` of the adversaries
against the word schemes and the coin types of encryption are nonempty.

* For every `n` and every adversary `A` that sees the public key, chooses two words of length
  `ℓ n` and guesses which one is encrypted, one of the two reductions
  `B = bitwiseReduction (encR n) (ρ n) A b`, for `b` one of `A`'s two words, satisfies
  `pubCpaAdvantage (bitwiseScheme (E n) (ℓ n)) A ≤ 2 * ℓ n * pubCpaAdvantage (E n) B`.
  The `j`-th hybrid of word `b` replaces its first `j` bits by zeros (`false`). `B` draws
  `A`'s coins, a coordinate `j < ℓ n` uniformly at random and a coin of `ρ n` for each
  coordinate, encrypts the bits of the `j`-th hybrid with `encR n` at every coordinate other
  than `j`, puts its challenge ciphertext, an encryption of bit `j` of word `b` or of `false`
  according to its challenge bit, at coordinate `j`, and outputs `A`'s guess. For `ℓ n = 0`
  it challenges with `false` twice.
* If moreover `ℓ n ≤ n ^ d` for some `d` and all large `n`, the admissible class `AdmB` of
  adversary families against `E` contains, for both words, the reductions of every family in
  the admissible class `AdmA` against the word schemes, and `E` is CPA secure against `AdmB`
  (`PubCPASecure`), then the word schemes are CPA secure against `AdmA`.

The theorem states no running time: there is no cost model, and the running-time requirement on
`B` is outside the statement, reflected only in the explicit construction of `B`, which runs `A`
on the same coins and evaluates `encR n` at the coordinates other than `j`.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6,
Section 11.3.2, Theorem 11.1 and its proof (the hybrid argument for several messages encrypted
under one public key, from one sequence of messages directly to the other).

Source: C. Gentry, *A Fully Homomorphic Encryption Scheme*, PhD thesis, Stanford University,
2009, p. 9 (encrypted secret-key bits are indistinguishable from encryptions of `0` by a standard
hybrid argument), the route through the all-zero word taken here.

Source: C. Gentry, *Fully Homomorphic Encryption Using Ideal Lattices*, Proceedings of the
Forty-First Annual ACM Symposium on Theory of Computing (STOC 2009), p. 171: key generation of
the leveled scheme encrypts the `ℓ` plaintext elements of a secret key one by one, and the
reduction of Theorem 4, stated without proof, loses the factor `ℓ (d + 1)`, in which this argument
is implicit. -/
theorem pubCPASecure_bitwiseScheme {PK SK C Rnd R : ℕ → Type*}
    [∀ n, Nonempty (R n)] [∀ n, Nonempty (Rnd n)]
    (E : (n : ℕ) → PKEScheme Bool (PK n) (SK n) (C n)) (ℓ : ℕ → ℕ)
    (encR : (n : ℕ) → PK n → Bool → Rnd n → C n) (ρ : (n : ℕ) → PMF (Rnd n))
    (hE : ∀ n pk m, (E n).enc pk m = (ρ n).map (encR n pk m))
    (AdmA : ((n : ℕ) → PubCPAAdversary (Fin (ℓ n) → Bool) (PK n) (Fin (ℓ n) → C n) (R n)) → Prop)
    (AdmB : ((n : ℕ) → PubCPAAdversary Bool (PK n) (C n) (R n × ℕ × (Fin (ℓ n) → Rnd n))) →
      Prop) :
    (∀ n (A : PubCPAAdversary (Fin (ℓ n) → Bool) (PK n) (Fin (ℓ n) → C n) (R n)),
      ∃ b : Bool, pubCpaAdvantage (bitwiseScheme (E n) (ℓ n)) A ≤
        2 * ℓ n * pubCpaAdvantage (E n) (bitwiseReduction (encR n) (ρ n) A b)) ∧
    ((∃ d N : ℕ, ∀ n, N ≤ n → ℓ n ≤ n ^ d) →
      (∀ A, AdmA A → ∀ b, AdmB fun n => bitwiseReduction (encR n) (ρ n) (A n) b) →
      PubCPASecure E (fun n => R n × ℕ × (Fin (ℓ n) → Rnd n)) AdmB →
      PubCPASecure (fun n => bitwiseScheme (E n) (ℓ n)) R AdmA) := by
  refine ⟨fun n A => exists_pubCpaAdvantage_bitwiseScheme_le (hE n) A, ?_⟩
  rintro ⟨d, N, hℓ⟩ hadm hsec A hA
  have hsum := ((hsec _ (hadm A hA true)).add (hsec _ (hadm A hA false))).mul_of_poly_bound
    (g := fun n => (ℓ n : ℝ)) (d := d)
    ⟨N, fun n hn => ⟨Nat.cast_nonneg _, by exact_mod_cast hℓ n hn⟩⟩
  exact hsum.mono fun n => pubCpaAdvantage_bitwiseScheme_le_add (hE n) (A n)

end Cslib.Crypto.PublicKey
