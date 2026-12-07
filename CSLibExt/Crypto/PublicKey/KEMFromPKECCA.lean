/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.KEMCCA

/-!
# CCA-secure key encapsulation from CCA-secure public-key encryption

A public-key encryption scheme `S : PKEScheme M PK SK C` whose message space contains the key
space `K`, embedded by `ι : K ↪ M`, gives a key-encapsulation mechanism `KEMScheme.ofPKE S ι`:
encapsulation draws a uniform key `k` and outputs it with `Enc_pk(ι k)`, and decapsulation
decrypts, rejecting a message outside the image of `ι` (Boneh and Shoup, Exercise 11.9(e), where
`ι` is the identity). `KEMScheme.ofPKE_correct`: it is correct when `S` is.

`kemCcaAdvantage_ofPKE`: for every KEM CCA adversary `A`, the KEM CCA advantage of `A` equals the
public-key CCA advantage (`pubCcaGame`) of the reduction `A.toPubCCA ι`, and `A`'s distinguishing
advantage between the real-key and the random-key worlds is twice it. This is an exact, concrete
form of Boneh and Shoup's Exercise 12.5(f), which states, for `ι` the identity, that the KEM is 1CCA
secure when the scheme is, with no reduction and no bound. The reduction submits two independent
uniform keys `(ι k₀, ι k₁)` as its challenge messages and gives `k₀` to `A` as the candidate key:
when the challenge encrypts `ι k₀` this is the real-key world, and when it encrypts `ι k₁` the
candidate key is uniform and independent of the encapsulated key. It forwards each decapsulation
query of `A` unchanged to its decryption oracle (`queries_decodeAnswers`) and decodes the answer,
makes no other queries (`KEMCCAAdversary.toPubCCA_queryBounded`), and so queries its challenge
ciphertext exactly when `A` queries the challenge encapsulation, which both oracles answer with `⊥`.
The experiments then agree for each challenge bit (`kemCcaExp_ofPKE`).

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Exercises 11.9(e) and 12.5(f).
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.KEM

open Cslib.Crypto.Framework FreeM OracleComp
open Cslib.Probability.PMF (uniformOfFintype)

variable {M K PK SK C R : Type*}

/-! ### The KEM of a public-key scheme -/

section Construction

variable [Fintype K] [Nonempty K]

/-- **KEM of a public-key encryption scheme.** For a scheme `S` whose message space contains the
key space `K`, embedded by `ι`: encapsulation draws a uniform key `k` and outputs it with an
encryption of `ι k`; decapsulation decrypts and returns the key `k` with `ι k` the decrypted
message, and `⊥` when decryption fails or the message is not of that form.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
Exercise 11.9(e), for `ι` the identity: a scheme whose message space is the key space. -/
noncomputable def KEMScheme.ofPKE (S : PKEScheme M PK SK C) (ι : K ↪ M) : KEMScheme K PK SK C where
  gen := S.gen
  encaps pk := (uniformOfFintype K).bind fun k => (S.enc pk (ι k)).map fun c => (k, c)
  decaps sk c := (S.dec sk c).bind (Function.partialInv ι)

-- A correct public-key scheme gives a correct KEM.
theorem KEMScheme.ofPKE_correct {S : PKEScheme M PK SK C} (hS : S.Correct) (ι : K ↪ M) :
    (KEMScheme.ofPKE S ι).Correct := by
  intro kp hkp ke hke
  simp only [KEMScheme.ofPKE, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hke ⊢
  obtain ⟨k, -, c, hc, rfl⟩ := hke
  rw [hS kp hkp (ι k) c hc, Option.bind_some, Function.partialInv_left ι.injective]

end Construction

/-! ### The reduction -/

-- Run an algorithm with decapsulation queries against a decryption oracle: each query is
-- forwarded unchanged, and each answer `m` is decoded to the key `k` with `ι k = m` (`⊥` if none).
noncomputable def decodeAnswers (ι : K ↪ M) {α : Type*} :
    OracleComp C (Option K) α → OracleComp C (Option M) α
  | .pure a => .pure a
  | .liftBind c k => .liftBind c fun m => decodeAnswers ι (k (m.bind (Function.partialInv ι)))

-- Against a randomized oracle, decoding the answers is running against the decoded oracle.
theorem evalPMF_decodeAnswers (ι : K ↪ M) {α : Type*} (O : C → PMF (Option M)) :
    ∀ c : OracleComp C (Option K) α, evalPMF O (decodeAnswers ι c) =
      evalPMF (fun e => (O e).map fun m => m.bind (Function.partialInv ι)) c
  | .pure _ => rfl
  | .liftBind e k => by
    rw [decodeAnswers, evalPMF_liftBind, evalPMF_liftBind, PMF.bind_map]
    congr 1
    funext m
    exact evalPMF_decodeAnswers ι O (k _)

-- The queries are those of the algorithm against the decoded oracle: none is added or changed.
theorem queries_decodeAnswers (ι : K ↪ M) {α : Type*} (O : C → Option M) :
    ∀ c : OracleComp C (Option K) α, queries O (decodeAnswers ι c) =
      queries (fun e => (O e).bind (Function.partialInv ι)) c
  | .pure _ => rfl
  | .liftBind e k => congrArg (e :: ·) (queries_decodeAnswers ι O (k _))

-- Decoding the answers keeps every query bound.
theorem isQueryBounded_decodeAnswers (ι : K ↪ M) {α : Type*} :
    ∀ {q : ℕ} {c : OracleComp C (Option K) α}, IsQueryBounded q c →
      IsQueryBounded q (decodeAnswers ι c)
  | _, .pure _, _ => trivial
  | 0, .liftBind _ _, h => h.elim
  | _ + 1, .liftBind _ _, h => fun _ => isQueryBounded_decodeAnswers ι (h _)

variable [Fintype K] [Nonempty K]

/-- **Public-key CCA adversary built from a KEM CCA adversary.** Its coins are the coins `r` of
`A` and two independent uniform keys `k₀` and `k₁`; it submits `(ι k₀, ι k₁)` as its challenge
messages without querying its oracle, then runs `A` on the public key, the challenge ciphertext,
the candidate key `k₀` and the coins `r`, forwarding each decapsulation query to its decryption
oracle and decoding each answer `m` to the key `k` with `ι k = m`, or to `⊥` if there is none.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
Exercise 12.5(f), which states, for `ι` the identity, that the KEM of Exercise 11.9(e) is 1CCA
secure when the scheme is, and gives no reduction. -/
noncomputable def KEMCCAAdversary.toPubCCA (ι : K ↪ M) (A : KEMCCAAdversary PK C K R) :
    PubCCAAdversary M PK C (R × K × K) where
  coins := A.coins.bind fun r => (uniformOfFintype K).bind fun k₀ =>
    (uniformOfFintype K).map fun k₁ => (r, k₀, k₁)
  run pk ω := pure ((ι ω.2.1, ι ω.2.2), fun c => decodeAnswers ι (A.guess pk c ω.2.1 ω.1))

-- The reduction makes at most as many decryption queries as `A` makes decapsulation queries.
theorem KEMCCAAdversary.toPubCCA_queryBounded (ι : K ↪ M) {A : KEMCCAAdversary PK C K R} {q : ℕ}
    (hA : A.QueryBounded q) : (A.toPubCCA ι).QueryBounded q := fun pk ω c =>
  isQueryBounded_decodeAnswers ι (hA pk c ω.2.1 ω.1)

/-! ### Security -/

variable [DecidableEq C]

-- The decryption oracle, with its answers decoded, is the decapsulation oracle of the KEM.
theorem map_pubDecOracle (S : PKEScheme M PK SK C) (ι : K ↪ M) (sk : SK) (ch : C) :
    (fun e => (pubDecOracle S sk (some ch) e).map fun m => m.bind (Function.partialInv ι)) =
      decapsOracle (KEMScheme.ofPKE S ι) sk ch := by
  funext e
  simp only [pubDecOracle, decapsOracle, KEMScheme.ofPKE, PMF.pure_map, Option.some.injEq]
  split_ifs <;> rfl

-- The KEM CCA experiment of `A` is the public-key CCA experiment of the reduction, for each
-- challenge bit.
theorem kemCcaExp_ofPKE (S : PKEScheme M PK SK C) (ι : K ↪ M) (A : KEMCCAAdversary PK C K R)
    (b : Bool) : kemCcaExp (KEMScheme.ofPKE S ι) A b = pubCcaExp S (A.toPubCCA ι) b := by
  have hgen : (KEMScheme.ofPKE S ι).gen = S.gen := rfl
  have henc : ∀ pk, (KEMScheme.ofPKE S ι).encaps pk =
      (uniformOfFintype K).bind fun k => (S.enc pk (ι k)).map fun c => (k, c) := fun _ => rfl
  simp only [kemCcaExp, pubCcaExp, KEMCCAAdversary.toPubCCA, hgen, henc, evalPMF_pure,
    PMF.pure_bind, evalPMF_decodeAnswers, map_pubDecOracle, PMF.bind_bind, PMF.bind_map,
    Function.comp_def]
  congr 1
  funext kp
  congr 1
  funext r
  cases b
  · simp only [challengeKey, Bool.false_eq_true, ite_false, PMF.pure_bind, pick_false,
      PMF.bind_const]
  · simp only [challengeKey, ite_true, pick_true]
    rw [PMF.bind_comm (uniformOfFintype K)]
    congr 1
    funext k₁
    exact (PMF.bind_comm _ _ _).symm

/-- **CCA-secure key encapsulation from CCA-secure public-key encryption.** Let `S` be a
public-key scheme whose message space contains the finite, nonempty key space `K`, embedded by
`ι`, and `A` a CCA adversary against the KEM `KEMScheme.ofPKE S ι`, which encapsulates a uniform
key `k` as an encryption of `ι k` and decapsulates by decrypting, rejecting a message outside the
image of `ι`. The KEM CCA advantage of `A` equals the public-key CCA advantage of the reduction
`A.toPubCCA ι` against `S`, and the distinguishing advantage of `A` between the real-key and the
random-key experiments is twice it.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
Exercise 12.5(f), which states, for `ι` the identity, that the KEM of Exercise 11.9(e) is 1CCA
secure when the scheme is; it gives no reduction and no bound. -/
theorem kemCcaAdvantage_ofPKE (S : PKEScheme M PK SK C) (ι : K ↪ M)
    (A : KEMCCAAdversary PK C K R) :
    kemCcaAdvantage (KEMScheme.ofPKE S ι) A = pubCcaAdvantage S (A.toPubCCA ι) ∧
      advantage (kemCcaExp (KEMScheme.ofPKE S ι) A true)
          (kemCcaExp (KEMScheme.ofPKE S ι) A false) =
        2 * pubCcaAdvantage S (A.toPubCCA ι) := by
  have h : kemCcaExp (KEMScheme.ofPKE S ι) A = pubCcaExp S (A.toPubCCA ι) :=
    funext (kemCcaExp_ofPKE S ι A)
  refine ⟨?_, ?_⟩
  · rw [kemCcaAdvantage, kemCcaGame, h]
    rfl
  · rw [h, pubCcaAdvantage_eq]
    ring

end Cslib.Crypto.PublicKey.KEM
