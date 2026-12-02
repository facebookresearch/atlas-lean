/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.CpaPureStages
public import CSLibExt.Crypto.PublicKey.SemanticSecurity
public import Mathlib.Data.FinEnum

/-!
# Semantic security implies security against message recovery

A message-recovery adversary receives an encryption `c ← Enc_k(m)` of a uniform message `m` under
a key `k ← Gen` and tries to output `m` (Boneh and Shoup, Attack Game 2.2). Boneh and Shoup's
Theorem 2.7 says that semantic security rules this out. Their proof turns a recovery adversary
`A` into a semantic-security adversary `B` that submits two independent uniform messages `m₀`,
`m₁`, runs `A` once on the challenge ciphertext and outputs `1` exactly when `A` returns `m₁`.
When the challenger encrypts `m₁`, `B` outputs `1` exactly when `A` recovers the uniform message
`m₁`; when it encrypts `m₀`, the ciphertext is independent of `m₁`, and `B` outputs `1` with
probability `1/|M|`.

The semantic-security game only admits challenge pairs of equal length (Boneh and Shoup,
Attack Game 2.1 and Remark 2.1), which two uniform messages are only when every message has the
same length. This file works with private-key schemes `SymmEncScheme` (any key distribution,
possibly randomized encryption, decryption unused) and finite nonempty message types with
decidable equality, and states the theorem for the `L`-bit strings `BitVec L`.

* `MRAdversary`, `mrExp`: the message-recovery adversary and experiment (Attack Game 2.2).
* `MRAdversary.toSSAdversary`: the adversary `B` above, a `CPAAdversary` that makes no encryption
  query (`toSSAdversary_queryBounded`). The framework's `cpaExp` with challenge bit `b` against
  such an adversary is Experiment `b` of the one-time semantic-security game (Attack Game 2.1),
  and Boneh and Shoup's advantage `SSadv[B] = |Pr[W₀] - Pr[W₁]|` is
  `advantage (cpaExp S B false) (cpaExp S B true)`, twice the framework's guessing advantage
  `cpaAdvantage S B`.
* `oneTimePKE`: a private-key scheme as a public-key scheme with trivial keys whose encryption
  draws a fresh key, so that semantic security with error `ε`, as `SemanticallySecure` of
  `CSLibExt.Crypto.PublicKey.SemanticSecurity` defines it, applies to one encryption under a key
  the adversary never sees.
* `cpaExp_toSSAdversary_true`, `winProb_cpaExp_toSSAdversary_false`,
  `winProb_mrExp_sub_inv_card` and `winProb_mrExp_le_inv_card_add`: for every private-key scheme
  on a finite nonempty message type `M` and every recovery adversary `A`,
  `Pr[A recovers] - 1/|M| = Pr[W₁] - Pr[W₀] ≤ SSadv[A.toSSAdversary]`. Boneh and Shoup note that
  equality holds in their inequality (2.5). When messages have several lengths, `A.toSSAdversary`
  may submit pairs of different lengths, which Attack Game 2.1 does not admit.
* `winProb_mrExp_le_inv_card_add_of_semanticallySecure`: if `oneTimePKE S` is semantically secure
  with error `ε` for the coins of `A`, information in `Unit`, guesses in `M` and a length function
  that gives every message the same length, then `Pr[A recovers] ≤ 1/|M| + ε`, since the ideal
  adversary, which sees only that length, guesses a uniform message with probability `1/|M|`.
  `SemanticallySecure` counts every function as an adversary, so this is a statement about
  statistical security; the computational content is the bound above, stated per adversary.
* `winProb_mrExp_le_of_semanticSecurity`: both bounds for `BitVec L`, where `1/|M| = 2^{-L}`, and
  an example of what goes wrong when messages have several lengths, which is not in Boneh and
  Shoup's book. On the message space `{0, 00}` (`zeroOrDoubleZero`), with the length of a bit
  string as length, two messages of equal length are equal. So the identity cipher
  (`identityCipher`) gives advantage `0` to every semantic-security adversary that makes no query
  and submits pairs of equal length, and its one-time view is semantically secure with error `0`
  for that length function, yet outputting the ciphertext recovers the message with probability
  `1`, which is `1/2` more than guessing.

The framework has no cost model. The running time of `B`, that of `A` plus sampling two uniform
messages and comparing two messages, is recorded by its explicit construction, not by a
hypothesis.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
  §2.2.2 (Attack Game 2.1, Definition 2.2, Remark 2.1) and §2.2.3.1 (Attack Game 2.2,
  Definition 2.3, Theorem 2.7). <https://toc.cryptobook.us/book.pdf>
-/

@[expose] public section

namespace Cslib.Crypto.SymmetricKey.MessageRecovery

open Cslib.Crypto.Framework Cslib.Crypto.PublicKey.SemanticSecurity
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)

/-- **A message-recovery adversary** (Boneh and Shoup, Attack Game 2.2): with coins `r` drawn
from `coins`, it maps a ciphertext `c` to its guess `guess c r` of the encrypted message.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
§2.2.3.1, Attack Game 2.2. -/
structure MRAdversary (M C R : Type*) where
  /-- The distribution of the adversary's random coins. -/
  coins : PMF R
  /-- The guessed message, as a function of the ciphertext and the coins. -/
  guess : C → R → M

/-- **The one-time public-key view of a private-key scheme.** For a private-key scheme `S`, the
public-key scheme whose public and secret keys are trivial, whose encryption of `m` draws a fresh
key `k ← Gen` and returns `Enc_k(m)`, as the challenger of Boneh and Shoup's one-time game does,
and whose decryption always fails.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
§2.2.2, Attack Game 2.1. -/
noncomputable def oneTimePKE {M K C : Type*} (S : SymmEncScheme M K C) :
    PKEScheme M Unit Unit C where
  gen := PMF.pure ((), ())
  enc _ m := S.gen.bind fun k => S.enc k m
  dec _ _ := none

-- The real semantic-security experiment of the one-time view: draw `x ← X` and the coins `r`,
-- encrypt `x` under a fresh key and test the adversary's answer.
theorem ssReal_oneTimePKE {M K C R H T : Type*} [DecidableEq T] (S : SymmEncScheme M K C)
    (coins : PMF R) (A : Unit → C → H → R → T) (X : PMF M) (h : M → H) (f : M → T) :
    ssReal (oneTimePKE S) coins A X h f = X.bind fun x => coins.bind fun r =>
      (S.gen.bind fun k => S.enc k x).map fun c => decide (A () c (h x) r = f x) := by
  simp only [ssReal, oneTimePKE, PMF.pure_bind]

section Experiments

variable {M K C R : Type*} [Fintype M] [Nonempty M] [DecidableEq M]

/-- **The message-recovery experiment** (Boneh and Shoup, Attack Game 2.2) of a private-key
scheme `S` on a finite nonempty message type `M` with decidable equality: draw a uniform message
`m`, a key `k ← Gen`, a ciphertext `c ← Enc_k(m)` and the adversary's coins `r`, and output `1`
exactly when the adversary's guess `A.guess c r` is `m`.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
§2.2.3.1, Attack Game 2.2. -/
noncomputable def mrExp (S : SymmEncScheme M K C) (A : MRAdversary M C R) : PMF Bool :=
  (uniformOfFintype M).bind fun m => S.gen.bind fun k => (S.enc k m).bind fun c =>
    A.coins.map fun r => decide (A.guess c r = m)

/-- **The semantic-security adversary built from a message-recovery adversary** (Boneh and
Shoup, proof of Theorem 2.7), on a finite nonempty message type with decidable equality. Its
coins are two independent uniform messages `m₀`, `m₁` and coins `r` of `A`. It submits the
challenge pair `(m₀, m₁)` without querying its encryption oracle, runs `A` once on the challenge
ciphertext `c` with the coins `r`, and outputs `1` exactly when `A.guess c r = m₁`. Besides that
run of `A`, it only samples two uniform messages and compares two messages.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
§2.2.3.1, proof of Theorem 2.7. -/
noncomputable def MRAdversary.toSSAdversary (A : MRAdversary M C R) :
    CPAAdversary M C (M × M × R) where
  coins := (uniformOfFintype M).bind fun m₀ => (uniformOfFintype M).bind fun m₁ =>
    A.coins.map fun r => (m₀, m₁, r)
  run ω := OracleComp.done ((ω.1, ω.2.1),
    fun c => OracleComp.done (decide (A.guess c ω.2.2 = ω.2.1)))

-- The two stages of `A.toSSAdversary` make no query.
theorem toSSAdversary_run (A : MRAdversary M C R) (ω : M × M × R) :
    A.toSSAdversary.run ω = OracleComp.done ((ω.1, ω.2.1),
      fun c => OracleComp.done (decide (A.guess c ω.2.2 = ω.2.1))) := rfl

-- `A.toSSAdversary` makes no encryption query, so it plays the one-time game.
theorem toSSAdversary_queryBounded (A : MRAdversary M C R) : A.toSSAdversary.QueryBounded 0 :=
  fun _ _ => trivial

-- The experiment against `A.toSSAdversary` with challenge bit `b`, written out.
theorem cpaExp_toSSAdversary (S : SymmEncScheme M K C) (A : MRAdversary M C R) (b : Bool) :
    cpaExp S A.toSSAdversary b = (uniformOfFintype M).bind fun m₀ =>
      (uniformOfFintype M).bind fun m₁ => A.coins.bind fun r =>
        (S.gen.bind fun k => S.enc k (pick (m₀, m₁) b)).map fun c =>
          decide (A.guess c r = m₁) := by
  rw [cpaExp_eq_bind_map_of_run_eq_pure S A.toSSAdversary (toSSAdversary_run A) b]
  simp only [MRAdversary.toSSAdversary, PMF.bind_bind, PMF.bind_map, Function.comp_def]

omit [Fintype M] [Nonempty M] in
-- Drawing the adversary's coins before or after the ciphertext.
theorem coins_bind_map_eq (E : PMF C) (A : MRAdversary M C R) (m : M) :
    (A.coins.bind fun r => E.map fun c => decide (A.guess c r = m)) =
      E.bind fun c => A.coins.map fun r => decide (A.guess c r = m) := by
  simp only [← PMF.bind_pure_comp, Function.comp_def]
  exact PMF.bind_comm _ _ _

-- When the challenger encrypts `m₁`, the adversary `A.toSSAdversary` outputs `1` exactly when
-- `A` recovers the uniform message `m₁`.
theorem cpaExp_toSSAdversary_true (S : SymmEncScheme M K C) (A : MRAdversary M C R) :
    cpaExp S A.toSSAdversary true = mrExp S A := by
  rw [cpaExp_toSSAdversary]
  simp only [pick_true, PMF.bind_const]
  unfold mrExp
  refine congrArg _ (funext fun m => ?_)
  rw [coins_bind_map_eq, PMF.bind_bind]

-- A guess drawn independently of a uniform message equals it with probability `1/|M|`.
theorem winProb_uniform_bind_map (ν : PMF M) :
    winProb ((uniformOfFintype M).bind fun m => ν.map fun x => decide (x = m)) =
      (Fintype.card M : ℝ)⁻¹ := by
  have hmass (m : M) : winProb (ν.map fun x => decide (x = m)) = (ν m).toReal := by
    simp [winProb, PMF.map_apply, tsum_fintype]
  have hsum : ∑ m, (ν m).toReal = 1 := by
    have h := ν.tsum_coe
    rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum fun m _ => ν.apply_ne_top m, h, ENNReal.toReal_one]
  rw [winProb_bind]
  simp only [hmass, uniformOfFintype_apply, tsum_fintype, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← Finset.mul_sum, hsum, mul_one]

-- When the challenger encrypts `m₀`, the ciphertext is independent of `m₁`, and
-- `A.toSSAdversary` outputs `1` with probability `1/|M|`.
theorem winProb_cpaExp_toSSAdversary_false (S : SymmEncScheme M K C) (A : MRAdversary M C R) :
    winProb (cpaExp S A.toSSAdversary false) = (Fintype.card M : ℝ)⁻¹ := by
  rw [cpaExp_toSSAdversary]
  simp only [pick_false]
  rw [PMF.bind_comm (uniformOfFintype M) (uniformOfFintype M)]
  convert winProb_uniform_bind_map ((uniformOfFintype M).bind fun m₀ => A.coins.bind fun r =>
    (S.gen.bind fun k => S.enc k m₀).map fun c => A.guess c r) using 3 with m₁
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]

-- Boneh and Shoup's (2.5), with equality: `Pr[A recovers] - 1/|M| = Pr[W₁] - Pr[W₀]`.
theorem winProb_mrExp_sub_inv_card (S : SymmEncScheme M K C) (A : MRAdversary M C R) :
    winProb (mrExp S A) - (Fintype.card M : ℝ)⁻¹ =
      winProb (cpaExp S A.toSSAdversary true) - winProb (cpaExp S A.toSSAdversary false) := by
  rw [cpaExp_toSSAdversary_true, winProb_cpaExp_toSSAdversary_false]

-- Boneh and Shoup's (2.5): `Pr[A recovers] ≤ 1/|M| + SSadv[A.toSSAdversary]`.
theorem winProb_mrExp_le_inv_card_add (S : SymmEncScheme M K C) (A : MRAdversary M C R) :
    winProb (mrExp S A) ≤ (Fintype.card M : ℝ)⁻¹ +
      advantage (cpaExp S A.toSSAdversary false) (cpaExp S A.toSSAdversary true) := by
  have h := winProb_mrExp_sub_inv_card S A
  rw [advantage_comm, advantage]
  linarith [le_abs_self (winProb (cpaExp S A.toSSAdversary true) -
    winProb (cpaExp S A.toSSAdversary false))]

-- Semantic security with error `ε`, for a length function that gives every message the length
-- `n`, bounds the probability of recovering a uniform message by `1/|M| + ε`.
theorem winProb_mrExp_le_inv_card_add_of_semanticallySecure (S : SymmEncScheme M K C)
    (A : MRAdversary M C R) (n : ℕ) {ε : ℝ}
    (hS : SemanticallySecure (oneTimePKE S) (fun _ => n) A.coins Unit M ε) :
    winProb (mrExp S A) ≤ (Fintype.card M : ℝ)⁻¹ + ε := by
  obtain ⟨A', hA'⟩ := hS fun _ c _ r => A.guess c r
  have h := hA' (uniformOfFintype M) (fun _ => ()) id
  have hreal : ssReal (oneTimePKE S) A.coins (fun _ c _ r => A.guess c r) (uniformOfFintype M)
      (fun _ => ()) id = mrExp S A := by
    rw [ssReal_oneTimePKE, ← cpaExp_toSSAdversary_true, cpaExp_toSSAdversary]
    simp only [pick_true, PMF.bind_const, id]
  have hideal : winProb (ssIdeal (fun _ => n) A' (uniformOfFintype M) (fun _ => ()) id) =
      (Fintype.card M : ℝ)⁻¹ :=
    winProb_uniform_bind_map (A' n ())
  rw [hreal, hideal] at h
  exact h

end Experiments

/-! ### The equal-length hypothesis is needed -/

-- The message space `{0, 00}`: the bit strings `0` and `00`, of lengths one and two.
abbrev zeroOrDoubleZero : Finset (List Bool) := {[false], [false, false]}

instance : Nonempty zeroOrDoubleZero := ⟨⟨[false], by decide⟩⟩

-- The identity cipher: one key, and the ciphertext is the message.
noncomputable def identityCipher (M : Type*) : SymmEncScheme M Unit M where
  gen := PMF.pure ()
  enc _ m := PMF.pure m
  dec _ c := some c

-- The message-recovery adversary that outputs the ciphertext.
noncomputable def echo (M : Type*) : MRAdversary M M Unit where
  coins := PMF.pure ()
  guess c _ := c

-- Against the identity cipher, outputting the ciphertext always recovers the message.
theorem mrExp_identityCipher_echo (M : Type*) [Fintype M] [Nonempty M] [DecidableEq M] :
    mrExp (identityCipher M) (echo M) = PMF.pure true := by
  simp [mrExp, identityCipher, echo, PMF.pure_map, PMF.bind_const]

-- Two messages of `{0, 00}` of the same length are equal.
theorem zeroOrDoubleZero.eq_of_length_eq : ∀ m₀ m₁ : zeroOrDoubleZero,
    (m₀ : List Bool).length = (m₁ : List Bool).length → m₀ = m₁ := by
  decide

-- Every zero-query adversary that submits pairs of equal length has advantage `0` against the
-- identity cipher on `{0, 00}`.
theorem advantage_identityCipher_eq_zero {R : Type*}
    (B : CPAAdversary zeroOrDoubleZero zeroOrDoubleZero R) (hB : B.QueryBounded 0)
    (hLen : ∀ r ∈ B.coins.support, ∀ out, B.run r = OracleComp.done out →
      (out.1.1 : List Bool).length = (out.1.2 : List Bool).length) :
    advantage (cpaExp (identityCipher zeroOrDoubleZero) B false)
      (cpaExp (identityCipher zeroOrDoubleZero) B true) = 0 := by
  have h := cpaAdvantage_eq_zero_of_equal_admissible_ciphertext_laws_of_queryBounded_zero
    (identityCipher zeroOrDoubleZero) B
    (fun m₀ m₁ => (m₀ : List Bool).length = (m₁ : List Bool).length) hB hLen
    (fun m₀ m₁ hm => by rw [zeroOrDoubleZero.eq_of_length_eq m₀ m₁ hm])
  rw [cpaAdvantage_eq] at h
  rw [advantage_comm]
  linarith [advantage_nonneg (cpaExp (identityCipher zeroOrDoubleZero) B true)
    (cpaExp (identityCipher zeroOrDoubleZero) B false)]

-- The message of `{0, 00}` of length `n`, for `n` one or two.
def zeroOrDoubleZero.ofLength (n : ℕ) : zeroOrDoubleZero :=
  if n = 1 then ⟨[false], by decide⟩ else ⟨[false, false], by decide⟩

theorem zeroOrDoubleZero.ofLength_length :
    ∀ m : zeroOrDoubleZero, zeroOrDoubleZero.ofLength (m : List Bool).length = m := by
  decide

-- The identity cipher on `{0, 00}` is semantically secure with error `0`: the ideal adversary
-- reads the message off its length and runs the real adversary on it.
theorem semanticallySecure_identityCipher {R : Type*} (coins : PMF R) (H T : Type*)
    [DecidableEq T] :
    SemanticallySecure (oneTimePKE (identityCipher zeroOrDoubleZero))
      (fun m => (m : List Bool).length) coins H T 0 := by
  intro A
  refine ⟨fun n v => coins.map fun r => A () (zeroOrDoubleZero.ofLength n) v r, fun X h f => ?_⟩
  rw [add_zero, ssReal_oneTimePKE]
  refine le_of_eq (congrArg winProb ?_)
  simp only [ssIdeal, identityCipher, PMF.pure_bind, PMF.pure_map, PMF.map_comp,
    Function.comp_def, zeroOrDoubleZero.ofLength_length]
  rfl

/-! ### The theorem -/

universe u v w

/-- **Semantic security implies security against message recovery** (Boneh and Shoup,
Theorem 2.7, for the message space `{0,1}^L`, all of whose messages have length `L`). Let `S` be a
private-key scheme whose messages are the `L`-bit strings `BitVec L`, with any key distribution
and possibly randomized encryption, and let `A` be a message-recovery adversary.

1. The semantic-security adversary `A.toSSAdversary` makes no encryption query, so it plays the
   one-time semantic-security game (Attack Game 2.1), and `A` recovers a uniform message with
   probability at most `2^{-L} + SSadv`, where `SSadv = |Pr[W₀] - Pr[W₁]|` is the advantage of
   `A.toSSAdversary` between the experiments that encrypt `m₀` and `m₁`. Besides one run of `A`,
   `A.toSSAdversary` only samples two uniform `L`-bit messages and compares two `L`-bit strings.
2. If `S` is one-time semantically secure with error `ε`, that is, `oneTimePKE S` is
   semantically secure with error `ε` as the framework's `SemanticallySecure` defines it, for the
   coins of `A`, information in `Unit`, guesses in `BitVec L` and the length function
   `fun _ => L`, then `A` recovers a uniform message with probability at most `2^{-L} + ε`. Since
   `SemanticallySecure` counts every function as an adversary, this part is a statement about
   statistical security; the computational content is part 1, stated per adversary.
3. The two parts use that every message has the same length: part 1 so that Attack Game 2.1
   admits the pairs that `A.toSSAdversary` submits, which it does only when their two messages
   have the same length (the inequality itself holds for every finite message type), and part 2
   so that the length function is constant. Without it, both conclusions fail for a semantically
   secure cipher. On the message space `{0, 00}` (`zeroOrDoubleZero`), with the length of a bit
   string as length, two messages of equal length are equal. So the identity cipher (one key,
   ciphertext equal to the message) gives advantage `0` to every semantic-security adversary that
   makes no query and submits only pairs of equal length, and its one-time view `oneTimePKE` is
   `SemanticallySecure` with error `0` for that length function, every coin distribution, every
   information type and every guess type with decidable equality; yet the adversary that outputs
   the ciphertext recovers the message with probability `1/|M| + 1/2`, which is `1/2` more than
   guessing. Boneh and Shoup state Theorem 2.7 for every message space; this example is not in
   their book, whose Exercise 2.12 asks instead for a cipher secure against message recovery that
   is not semantically secure.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
§2.2.2 (Attack Game 2.1) and §2.2.3.1 (Attack Game 2.2, Theorem 2.7). -/
theorem winProb_mrExp_le_of_semanticSecurity :
    (∀ (L : ℕ) {K : Type u} {C : Type v} {R : Type w} (S : SymmEncScheme (BitVec L) K C)
        (A : MRAdversary (BitVec L) C R),
      A.toSSAdversary.QueryBounded 0 ∧
        winProb (mrExp S A) ≤ ((2 : ℝ) ^ L)⁻¹ +
          advantage (cpaExp S A.toSSAdversary false) (cpaExp S A.toSSAdversary true)) ∧
    (∀ (L : ℕ) {K : Type u} {C : Type v} {R : Type w} (S : SymmEncScheme (BitVec L) K C)
        (A : MRAdversary (BitVec L) C R) (ε : ℝ),
      SemanticallySecure (oneTimePKE S) (fun _ => L) A.coins Unit (BitVec L) ε →
        winProb (mrExp S A) ≤ ((2 : ℝ) ^ L)⁻¹ + ε) ∧
    (∀ m₀ m₁ : zeroOrDoubleZero, (m₀ : List Bool).length = (m₁ : List Bool).length → m₀ = m₁) ∧
    (∀ {R : Type w} (B : CPAAdversary zeroOrDoubleZero zeroOrDoubleZero R), B.QueryBounded 0 →
      (∀ r ∈ B.coins.support, ∀ out, B.run r = OracleComp.done out →
        (out.1.1 : List Bool).length = (out.1.2 : List Bool).length) →
      advantage (cpaExp (identityCipher zeroOrDoubleZero) B false)
        (cpaExp (identityCipher zeroOrDoubleZero) B true) = 0) ∧
    (∀ {R : Type w} (coins : PMF R) (H : Type u) (T : Type v) [DecidableEq T],
      SemanticallySecure (oneTimePKE (identityCipher zeroOrDoubleZero))
        (fun m => (m : List Bool).length) coins H T 0) ∧
    winProb (mrExp (identityCipher zeroOrDoubleZero) (echo zeroOrDoubleZero)) =
      (Fintype.card zeroOrDoubleZero : ℝ)⁻¹ + 1 / 2 := by
  have hcard (L : ℕ) : (Fintype.card (BitVec L) : ℝ) = 2 ^ L := by
    rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]
    push_cast
    rfl
  refine ⟨?_, ?_, zeroOrDoubleZero.eq_of_length_eq, ?_, ?_, ?_⟩
  · intro L K C R S A
    refine ⟨toSSAdversary_queryBounded A, ?_⟩
    simpa [hcard] using winProb_mrExp_le_inv_card_add S A
  · intro L K C R S A ε hS
    simpa [hcard] using winProb_mrExp_le_inv_card_add_of_semanticallySecure S A L hS
  · intro R B hB hLen
    exact advantage_identityCipher_eq_zero B hB hLen
  · intro R coins H T _
    exact semanticallySecure_identityCipher coins H T
  · have h2 : Fintype.card zeroOrDoubleZero = 2 := rfl
    rw [mrExp_identityCipher_echo, winProb_pure, h2]
    norm_num

end Cslib.Crypto.SymmetricKey.MessageRecovery
