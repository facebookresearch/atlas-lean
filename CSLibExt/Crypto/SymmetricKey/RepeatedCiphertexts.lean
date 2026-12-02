/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Games
public import CSLibExt.Crypto.Framework.Negligible
public import CSLibExt.Crypto.Hash.Birthday
public import Mathlib.Data.FinEnum

/-!
# CPA-secure ciphers rarely repeat ciphertexts

In the repeated-ciphertext game of Boneh and Shoup (Exercise 5.12), a key `k ← Gen` is drawn and
an adversary makes adaptive encryption queries, each a message `m` answered by a fresh encryption
`c ← Enc_k(m)`; it wins when two of the ciphertexts it receives are equal. Exercise 5.12 asks to
show that CPA security makes the winning probability negligible. This file proves it for correct
private-key schemes (`SymmEncScheme.Correct`; Boneh and Shoup's ciphers are correct by definition,
Section 2.2.1) on `n`-bit messages with `2 ^ (-n)` negligible, through the reduction `B` that pairs
each query with an independent uniform message.

* `RepeatAdversary` and `repeatGame`: the adversary, with coins and an oracle computation over the
  encryption oracle, and the game, which outputs `1` when two of the answers are equal.
  `RepeatAdversary.QueryBounded q` says that the adversary makes at most `q` queries along every
  path.
* `LRCPAAdversary` and `lrCpaExp`: the multi-challenge left-or-right CPA experiment of Boneh and
  Shoup (Attack Game 5.2), in which every query is a pair of messages `(m₀, m₁)`, answered in
  Experiment `b` by a fresh encryption of `m_b`. Their CPA advantage
  `CPAadv[B] = |Pr[W₀] - Pr[W₁]|`, where `W_b` is the event that `B` outputs `1` in Experiment `b`,
  is `advantage (lrCpaExp S B false) (lrCpaExp S B true)`. Messages are elements of a type, so the
  requirement that the two messages of a query have the same length is met when all messages have
  the same length, as the `n`-bit messages `BitVec n` do.
* `RepeatAdversary.toLRCPA A q`: the reduction `B`. It draws `q` independent uniform messages
  `ρ 0, …, ρ (q - 1)` up front, answers the query of `A` number `j` (counting from `0`), a message
  `m`, by the left-or-right query `(m, ρ j)`, and outputs `0` iff two of the answers are equal. In
  Experiment `0` the answers are those of the repeated-ciphertext game. In Experiment `1` they are
  encryptions of the `ρ j`, so two of them can be equal only if two of the `ρ j` are, as decryption
  recovers each `ρ j` for every key in the support of key generation.
  `RepeatAdversary.winProb_repeatGame_le`: for a correct scheme on a finite message type `M` with a
  default element, ciphertexts of decidable equality, and an adversary making at most `q` queries,
  `Pr[A wins] ≤ CPAadv[B] + q (q - 1) / (2 |M|)`, by the birthday bound
  `Cslib.Crypto.Birthday.collisionProb_le`.
* `LRCPAAdversary.toCPA B t`: for `t ≥ 1` and a message type with a default element, the hybrid
  reduction from the multi-challenge experiment to the framework's CPA indistinguishability
  experiment `cpaGame`, which has one challenge and an encryption oracle. It draws an index `i`
  uniformly below `t`, answers the queries of `B` before query number `i` with encryptions of their
  right messages, submits query number `i` as its challenge, and answers the later queries with
  encryptions of their left messages (a challenge of two default messages if `B` stops before
  query number `i`). It is the adversary of Boneh and Shoup's proof of Theorem 5.1, with the
  encryption oracle in place of the fresh keys of the multi-key game.
  `LRCPAAdversary.advantage_lrCpaExp_eq`: if `B` makes at most `q ≤ t` queries, then
  `CPAadv[B] = 2 t · cpaAdvantage S (B.toCPA t)` exactly, `t` times the distinguishing advantage
  of `B.toCPA t` (`cpaAdvantage` is the guessing advantage, half the distinguishing advantage). So
  `Pr[A wins] ≤ 2 t · cpaAdvantage S ((A.toLRCPA q).toCPA t) + q (q - 1) / (2 |M|)` for every
  `t ≥ max q 1` (`RepeatAdversary.winProb_repeatGame_le_cpaAdvantage`).
* `asymptoticallySecure_repeatGame`: for correct schemes `S n` on the `ℓ n`-bit messages
  `BitVec (ℓ n)`, with ciphertexts of decidable equality and `2 ^ (-ℓ n)` negligible: if every
  admissible family `A` of repeated-ciphertext adversaries has a polynomial `p` such that `A n`
  makes at most `p n` queries and the family `n ↦ ((A n).toLRCPA (p n)).toCPA (p n + 1)` is an
  admissible family of CPA adversaries, then CPA security against the admissible CPA adversaries
  (`AsymptoticallySecure` for `cpaAdvantage`) makes the winning probability of every admissible
  family negligible. The admissible classes are parameters, as in
  `CSLibExt.Crypto.Framework.Asymptotic`, which has no model of efficient computation;
  `asymptoticallySecure_repeatGame_of_polyQueryCPASecure` is the instance for adversaries with
  coins in nonempty types making polynomially many queries (`PolyQueryCPASecure`), whose hypothesis
  on the reduction holds.
* `cpa_rarely_repeats`: the bound of `B` for the `n`-bit messages `BitVec n`, where
  `q (q - 1) / (2 · 2 ^ n) = C(q, 2) / 2 ^ n`, together with `asymptoticallySecure_repeatGame`.

Exercise 5.12 states the bound `2 ε`, for the CPA advantage `ε` of an adversary built from `A`,
assuming that there are at least two messages, all of the same length, and that uniform messages
can be drawn efficiently. The bound of `B` has the birthday term in place of the factor `2`, and
that term is where `2 ^ (-n)` negligible is needed.

The framework has no cost model. The running time of `B`, that of `A` plus drawing `q` uniform
messages and checking the ciphertexts for a repetition, is recorded by its explicit construction,
not by a hypothesis; so is that of `B.toCPA t`, which also draws an index below `t`.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Section 2.2.1 (ciphers and their correctness), Section 5.2 (Theorem 5.1 and its proof),
  Section 5.3 (Attack Game 5.2 and Definition 5.2) and Exercise 5.12.
-/

@[expose] public section

namespace Cslib.Crypto.Framework

open FreeM OracleComp

local notation "U" => Cslib.Probability.PMF.uniformOfFintype

universe w u₁ u₂ u₃

variable {M K C R : Type*} {α : Type w}

/-! ### The repeated-ciphertext game -/

/-- **Repeated-ciphertext adversary** (Boneh and Shoup, Exercise 5.12): with coins `r ← coins`,
the computation `run r` makes adaptive queries to an encryption oracle, each a message, and
receives a ciphertext for each.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Exercise 5.12. -/
structure RepeatAdversary (M C R : Type*) where
  /-- The distribution of the adversary's random coins. -/
  coins : PMF R
  /-- The adversary's encryption queries, as a function of its coins. -/
  run : R → OracleComp M C Unit

-- The adversary makes at most `q` encryption queries along every path.
def RepeatAdversary.QueryBounded (q : ℕ) (A : RepeatAdversary M C R) : Prop :=
  ∀ r, IsQueryBounded q (A.run r)

/-- **Repeated-ciphertext game** (Boneh and Shoup, Exercise 5.12): a key `k ← Gen` and the
adversary's coins are drawn, the adversary runs with the oracle `Enc_k`, which answers every query
`m` with a fresh encryption of `m`, and the game outputs `1` (`true`) when two of the answers are
equal ciphertexts.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Exercise 5.12. -/
noncomputable def repeatGame [DecidableEq C] (S : SymmEncScheme M K C)
    (A : RepeatAdversary M C R) : PMF Bool :=
  S.gen.bind fun k => A.coins.bind fun r =>
    (evalLog (S.enc k) (A.run r)).map fun p => !decide (p.2.map Prod.snd).Nodup

/-! ### The multi-challenge left-or-right CPA experiment -/

/-- **Multi-challenge left-or-right CPA adversary** (Boneh and Shoup, Attack Game 5.2): with coins
`r ← coins`, the computation `run r` makes adaptive queries, each a pair of messages `(m₀, m₁)`,
receives a ciphertext for each, and outputs a bit.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Section 5.3, Attack Game 5.2. -/
structure LRCPAAdversary (M C R : Type*) where
  /-- The distribution of the adversary's random coins. -/
  coins : PMF R
  /-- The adversary's queries and its output bit, as a function of its coins. -/
  run : R → OracleComp (M × M) C Bool

-- The adversary makes at most `q` queries along every path.
def LRCPAAdversary.QueryBounded (q : ℕ) (A : LRCPAAdversary M C R) : Prop :=
  ∀ r, IsQueryBounded q (A.run r)

/-- **Multi-challenge left-or-right CPA experiment** (Boneh and Shoup, Attack Game 5.2,
Experiment `b`): a key `k ← Gen` and the adversary's coins are drawn, every query `(m₀, m₁)` of the
adversary is answered by a fresh encryption of `m_b` under `k`, that is of `m₀` for `b = false`
(Experiment `0`) and of `m₁` for `b = true` (Experiment `1`), and the experiment outputs the
adversary's bit.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Section 5.3, Attack Game 5.2. -/
noncomputable def lrCpaExp (S : SymmEncScheme M K C) (A : LRCPAAdversary M C R) (b : Bool) :
    PMF Bool :=
  S.gen.bind fun k => A.coins.bind fun r =>
    evalPMF (fun m : M × M => S.enc k (pick m b)) (A.run r)

-- `false` is at most as likely under `μ.bind f` as `g` under `μ` when, on the support of `μ`,
-- `f a` never outputs `false` unless `g a`.
private theorem bind_apply_false_le {β : Type*} (μ : PMF β) (f : β → PMF Bool) (g : β → Bool)
    (h : ∀ a ∈ μ.support, g a = false → f a false = 0) :
    (μ.bind f) false ≤ (μ.map g) true := by
  rw [PMF.bind_apply, PMF.map_apply]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · cases hg : g a
    · rw [h a ha hg]
      simp
    · simpa using mul_le_of_le_one_right' (PMF.coe_le_one (f a) false)
  · rw [(PMF.apply_eq_zero_iff μ a).mpr ha]
    simp

-- Negating the outcome of a game.
private theorem winProb_map_not (G : PMF Bool) : winProb (G.map not) = 1 - winProb G := by
  rw [← toReal_apply_false, winProb, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp

/-! ### The reduction from repeated ciphertexts -/

namespace RepeatAdversary

variable [DecidableEq C]

-- Run a computation, answering its query number `j` (counting from the given counter), a message
-- `m`, by the left-or-right query `(m, ρ j)`; output whether the ciphertexts received, after
-- `cs`, are pairwise distinct.
def pairRun (ρ : ℕ → M) : ℕ → List C → OracleComp M C α → OracleComp (M × M) C Bool
  | _, cs, .pure _ => .pure (decide cs.Nodup)
  | j, cs, .liftBind m k => .liftBind (m, ρ j) fun c => pairRun ρ (j + 1) (cs ++ [c]) (k c)

/-- **The left-or-right reduction of a repeated-ciphertext adversary**, a reduction for Boneh and
Shoup's Exercise 5.12: for an adversary `A` and a number `q`, the multi-challenge left-or-right CPA
adversary whose coins are the coins `r` of `A` together with `ρ : ℕ → M`, where
`ρ 0, …, ρ (q - 1)` are independent uniform messages and `ρ j` is the default message for `j ≥ q`.
It runs `A` on `r`, answers the query of `A` number `j` (counting from `0`), a message `m`, by the
left-or-right query `(m, ρ j)`, and outputs `1` (`true`) iff the ciphertexts it receives are
pairwise distinct, so `0` iff two of them are equal.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Exercise 5.12 (the repeated-ciphertext game). -/
noncomputable def toLRCPA [Fintype M] [Inhabited M] (A : RepeatAdversary M C R) (q : ℕ) :
    LRCPAAdversary M C (R × (ℕ → M)) where
  coins := A.coins.bind fun r => (U (Fin q → M)).map fun f : Fin q → M =>
    (r, fun j => if h : j < q then f ⟨j, h⟩ else default)
  run ω := pairRun ω.2 0 [] (A.run ω.1)

theorem isQueryBounded_pairRun (ρ : ℕ → M) : ∀ {n j : ℕ} {cs : List C} {c : OracleComp M C α},
    IsQueryBounded n c → IsQueryBounded n (pairRun ρ j cs c)
  | _, _, _, .pure _, _ => trivial
  | 0, _, _, .liftBind _ _, hc => hc.elim
  | _ + 1, _, _, .liftBind _ _, hc => by
    rw [pairRun]
    exact isQueryBounded_liftBind fun c => isQueryBounded_pairRun ρ (hc c)

-- The reduction makes as many queries as the adversary.
theorem toLRCPA_queryBounded [Fintype M] [Inhabited M] {A : RepeatAdversary M C R} {q : ℕ}
    (hA : A.QueryBounded q) : (A.toLRCPA q).QueryBounded q :=
  fun ω => isQueryBounded_pairRun ω.2 (hA ω.1)

-- Against the left messages, the reduction sees the answers of the repeated-ciphertext game.
theorem evalPMF_pairRun_left (O : M → PMF C) (ρ : ℕ → M) :
    ∀ (j : ℕ) (cs : List C) (c : OracleComp M C α),
      evalPMF (fun m : M × M => O m.1) (pairRun ρ j cs c) =
        (evalLog O c).map fun p => decide (cs ++ p.2.map Prod.snd).Nodup
  | _, cs, .pure _ => by
    rw [pairRun, evalPMF_pure', evalLog_pure, PMF.pure_map]
    simp
  | j, cs, .liftBind m k => by
    rw [pairRun, evalPMF_liftBind, evalLog_liftBind, PMF.map_bind]
    congr 1
    funext c
    rw [evalPMF_pairRun_left O ρ (j + 1) (cs ++ [c]) (k c), PMF.map_comp]
    congr 1
    funext p
    simp

-- Against the right messages, with an oracle whose answers decrypt to the query (`D`), and with
-- `ρ` injective below `q`, the answers stay pairwise distinct: the reduction outputs `1`.
theorem evalPMF_pairRun_right (O : M → PMF C) (D : C → Option M)
    (hO : ∀ m, ∀ c ∈ (O m).support, D c = some m) {q : ℕ} (ρ : ℕ → M)
    (hρ : ∀ i i', i < q → i' < q → ρ i = ρ i' → i = i') :
    ∀ {n j : ℕ} {cs : List C} {c : OracleComp M C α}, IsQueryBounded n c → j + n ≤ q →
      cs.Nodup → (∀ c' ∈ cs, ∃ i < j, D c' = some (ρ i)) →
        ∀ x ∈ (evalPMF (fun m : M × M => O m.2) (pairRun ρ j cs c)).support, x = true
  | _, _, cs, .pure _, _, _, hnd, _, x, hx => by
    rw [pairRun, evalPMF_pure', PMF.mem_support_pure_iff] at hx
    subst hx
    simpa using hnd
  | 0, _, _, .liftBind _ _, hc, _, _, _, _, _ => hc.elim
  | n + 1, j, cs, .liftBind m k, hc, hjq, hnd, hcs, x, hx => by
    rw [pairRun, evalPMF_liftBind, PMF.mem_support_bind_iff] at hx
    obtain ⟨c, hcO, hx⟩ := hx
    have hDc : D c = some (ρ j) := hO _ c hcO
    refine evalPMF_pairRun_right O D hO ρ hρ (hc c) (by omega) ?_ ?_ x hx
    · refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton c, fun a ha b hb hab => ?_⟩
      rw [List.mem_singleton] at hb
      subst hb hab
      obtain ⟨i, hi, hDa⟩ := hcs a ha
      rw [hDc, Option.some_inj] at hDa
      have := hρ j i (by omega) (by omega) hDa
      omega
    · intro c' hc'
      rcases List.mem_append.mp hc' with h | h
      · obtain ⟨i, hi, h'⟩ := hcs c' h
        exact ⟨i, by omega, h'⟩
      · rw [List.mem_singleton] at h
        subst h
        exact ⟨j, by omega, hDc⟩

-- In Experiment `0` the reduction outputs `0` exactly when the adversary wins.
theorem repeatGame_eq_map [Fintype M] [Inhabited M] (S : SymmEncScheme M K C)
    (A : RepeatAdversary M C R) (q : ℕ) :
    repeatGame S A = (lrCpaExp S (A.toLRCPA q) false).map not := by
  unfold repeatGame lrCpaExp
  rw [PMF.map_bind]
  congr 1
  funext k
  rw [toLRCPA, PMF.bind_bind, PMF.map_bind]
  congr 1
  funext r
  rw [PMF.bind_map]
  have hE : ∀ f : Fin q → M,
      ((fun ω : R × (ℕ → M) => evalPMF (fun m : M × M => S.enc k (pick m false))
          (pairRun ω.2 0 [] (A.run ω.1))) ∘
        fun f : Fin q → M => (r, fun j => if h : j < q then f ⟨j, h⟩ else default)) f =
        (evalLog (S.enc k) (A.run r)).map fun p => decide (p.2.map Prod.snd).Nodup := by
    intro f
    simp only [Function.comp_apply, pick_false]
    rw [evalPMF_pairRun_left]
    simp
  rw [show ((fun ω : R × (ℕ → M) => evalPMF (fun m : M × M => S.enc k (pick m false))
          (pairRun ω.2 0 [] (A.run ω.1))) ∘
        fun f : Fin q → M => (r, fun j => if h : j < q then f ⟨j, h⟩ else default)) =
      fun _ => (evalLog (S.enc k) (A.run r)).map fun p => decide (p.2.map Prod.snd).Nodup from
      funext hE, PMF.bind_const, PMF.map_comp]
  rfl

-- In Experiment `1` the reduction outputs `0` only if two of its uniform messages coincide.
theorem lrCpaExp_toLRCPA_true_false_le [Fintype M] [Inhabited M] (S : SymmEncScheme M K C)
    (hS : S.Correct) {A : RepeatAdversary M C R} {q : ℕ} (hA : A.QueryBounded q) :
    lrCpaExp S (A.toLRCPA q) true false ≤ Cslib.Crypto.Birthday.collisionGame M q true := by
  have hswap : lrCpaExp S (A.toLRCPA q) true = (U (Fin q → M)).bind fun f =>
      S.gen.bind fun k => A.coins.bind fun r =>
        evalPMF (fun m : M × M => S.enc k (pick m true))
          (pairRun (fun j => if h : j < q then f ⟨j, h⟩ else default) 0 [] (A.run r)) := by
    rw [PMF.bind_comm]
    unfold lrCpaExp
    congr 1
    funext k
    rw [PMF.bind_comm, toLRCPA, PMF.bind_bind]
    congr 1
    funext r
    rw [PMF.bind_map]
    rfl
  rw [hswap]
  unfold Cslib.Crypto.Birthday.collisionGame
  refine bind_apply_false_le _ _ _ fun f _ hf => ?_
  rw [PMF.apply_eq_zero_iff, PMF.mem_support_bind_iff]
  rintro ⟨k, hk, hx⟩
  rw [PMF.mem_support_bind_iff] at hx
  obtain ⟨r, -, hx⟩ := hx
  have hinj : Function.Injective f := by simpa using hf
  have := evalPMF_pairRun_right (S.enc k) (S.dec k) (fun m c hc => hS k hk m c hc)
    (q := q) (fun j => if h : j < q then f ⟨j, h⟩ else default)
    (fun i i' hi hi' hii' => by
      simp only [hi, hi', ↓reduceDIte] at hii'
      exact Fin.mk.inj (hinj hii'))
    (hA r) (by omega) List.nodup_nil (by simp) false hx
  exact Bool.false_ne_true this

-- The bound of the reduction for a finite message type.
theorem winProb_repeatGame_le [Fintype M] [Inhabited M] (S : SymmEncScheme M K C)
    (hS : S.Correct) {A : RepeatAdversary M C R} {q : ℕ} (hA : A.QueryBounded q) :
    winProb (repeatGame S A) ≤
      advantage (lrCpaExp S (A.toLRCPA q) false) (lrCpaExp S (A.toLRCPA q) true) +
        q * (q - 1) / (2 * Fintype.card M) := by
  have h1 : winProb (repeatGame S A) = 1 - winProb (lrCpaExp S (A.toLRCPA q) false) := by
    rw [repeatGame_eq_map S A q, winProb_map_not]
  have h2 : (lrCpaExp S (A.toLRCPA q) true false).toReal ≤
      Cslib.Crypto.Birthday.collisionProb M q :=
    ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lrCpaExp_toLRCPA_true_false_le S hS hA)
  have h3 := Cslib.Crypto.Birthday.collisionProb_le M q
  have h4 := toReal_apply_false (lrCpaExp S (A.toLRCPA q) true)
  have h5 : winProb (lrCpaExp S (A.toLRCPA q) true) - winProb (lrCpaExp S (A.toLRCPA q) false) ≤
      advantage (lrCpaExp S (A.toLRCPA q) false) (lrCpaExp S (A.toLRCPA q) true) := by
    rw [advantage, abs_sub_comm]
    exact le_abs_self _
  linarith

end RepeatAdversary

/-! ### From the left-or-right experiment to the CPA indistinguishability experiment -/

namespace LRCPAAdversary

-- Relabel every query `(m₀, m₁)` to `m₀`.
def leftQueries : OracleComp (M × M) C α → OracleComp M C α
  | .pure a => .pure a
  | .liftBind m k => .liftBind m.1 fun c => leftQueries (k c)

-- Relabel the query `(m₀, m₁)` number `j` (counting from the given counter) to `m₁` if `j < t`,
-- and to `m₀` otherwise.
def hybridQueries (t : ℕ) : ℕ → OracleComp (M × M) C α → OracleComp M C α
  | _, .pure a => .pure a
  | j, .liftBind m k =>
      .liftBind (if j < t then m.2 else m.1) fun c => hybridQueries t (j + 1) (k c)

-- Relabel the queries `(m₀, m₁)` numbered below `i` to `m₁`, and stop at query number `i`, with
-- that query as the challenge pair and, as the second stage, the rest of the computation with
-- its queries relabeled to `m₀`.
def splitAt [Inhabited M] (i : ℕ) :
    ℕ → OracleComp (M × M) C α → OracleComp M C ((M × M) × (C → OracleComp M C α))
  | _, .pure a => .pure ((default, default), fun _ => .pure a)
  | j, .liftBind m k =>
      if j < i then .liftBind m.2 fun c => splitAt i (j + 1) (k c)
      else .pure (m, fun c => leftQueries (k c))

/-- **The hybrid reduction of a multi-challenge CPA adversary**: for a multi-challenge
left-or-right CPA adversary `B` and a number `t ≥ 1`, the single-challenge CPA adversary
(`CPAAdversary`) whose coins are the coins `r` of `B` together with an index `i` drawn uniformly
from `0, …, t - 1`. Its first stage runs `B` on `r`, answers the queries `(m₀, m₁)` of `B`
numbered `0, …, i - 1` by encryption-oracle queries on `m₁`, and at the query of `B` number `i`
stops and outputs that pair as its challenge. Its second stage continues `B` with the challenge
ciphertext as the answer to that query, answers every later query `(m₀, m₁)` of `B` by an oracle
query on `m₀`, and outputs the bit of `B`. If `B` stops after at most `i` queries, the challenge
pair is `(default, default)` and the second stage outputs the bit of `B` without querying. This is
the adversary of Boneh and Shoup's proof of Theorem 5.1, which answers the queries of `B` other
than number `i` with fresh keys of its own, with the encryption oracle in place of those keys.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Section 5.2, proof of Theorem 5.1. -/
noncomputable def toCPA [Inhabited M] (B : LRCPAAdversary M C R) (t : ℕ) [NeZero t] :
    CPAAdversary M C (R × ℕ) where
  coins := B.coins.bind fun r => (U (Fin t)).map fun i : Fin t => (r, (i : ℕ))
  run ω := splitAt ω.2 0 (B.run ω.1)

theorem evalPMF_leftQueries (O : M → PMF C) : ∀ c : OracleComp (M × M) C α,
    evalPMF O (leftQueries c) = evalPMF (fun m : M × M => O m.1) c
  | .pure _ => rfl
  | .liftBind m k => by
    rw [leftQueries, evalPMF_liftBind, evalPMF_liftBind]
    congr 1
    funext c
    exact evalPMF_leftQueries O (k c)

theorem hybridQueries_of_le {t : ℕ} : ∀ {j : ℕ} (c : OracleComp (M × M) C α), t ≤ j →
    hybridQueries t j c = leftQueries c
  | _, .pure _, _ => rfl
  | j, .liftBind m k, h => by
    rw [hybridQueries, leftQueries, ite_eq_right (not_lt.mpr h)]
    congr 1
    funext c
    exact hybridQueries_of_le (k c) (by omega)

theorem evalPMF_hybridQueries_of_isQueryBounded (O : M → PMF C) {t : ℕ} :
    ∀ {n j : ℕ} {c : OracleComp (M × M) C α}, IsQueryBounded n c → j + n ≤ t →
      evalPMF O (hybridQueries t j c) = evalPMF (fun m : M × M => O m.2) c
  | _, _, .pure _, _, _ => rfl
  | 0, _, .liftBind _ _, hc, _ => hc.elim
  | n + 1, j, .liftBind m k, hc, h => by
    rw [hybridQueries, ite_eq_left (by omega), evalPMF_liftBind, evalPMF_liftBind]
    congr 1
    funext c
    exact evalPMF_hybridQueries_of_isQueryBounded O (hc c) (by omega)

-- The two stages of the hybrid reduction with challenge bit `b`, run on index `i`, are the
-- computation with the queries numbered below `i + 1` (for `b = true`) or `i` (for `b = false`)
-- relabeled to their right messages and the others to their left ones.
theorem evalPMF_splitAt [Inhabited M] (O : M → PMF C) (b : Bool) {i : ℕ} :
    ∀ {j : ℕ} (c : OracleComp (M × M) C α), j ≤ i →
      ((evalPMF O (splitAt i j c)).bind fun out =>
          (O (pick out.1 b)).bind fun ch => evalPMF O (out.2 ch)) =
        evalPMF O (hybridQueries (if b then i + 1 else i) j c)
  | _, .pure a, _ => by
    rw [splitAt, evalPMF_pure', PMF.pure_bind, hybridQueries, evalPMF_pure']
    exact PMF.bind_const _ _
  | j, .liftBind m k, h => by
    by_cases hj : j < i
    · rw [splitAt, ite_eq_left hj, hybridQueries, ite_eq_left (by split <;> omega),
        evalPMF_liftBind, evalPMF_liftBind, PMF.bind_bind]
      congr 1
      funext c
      exact evalPMF_splitAt O b (k c) (by omega)
    · obtain rfl : j = i := by omega
      rw [splitAt, ite_eq_right hj, evalPMF_pure', PMF.pure_bind, hybridQueries,
        evalPMF_liftBind]
      cases b with
      | false =>
        simp only [pick_false, Bool.false_eq_true, ↓reduceIte, lt_irrefl]
        congr 1
        funext c
        rw [hybridQueries_of_le (k c) (Nat.le_succ j)]
      | true =>
        simp only [pick_true, ↓reduceIte, Nat.lt_succ_self]
        congr 1
        funext c
        rw [hybridQueries_of_le (k c) le_rfl]

-- The hybrid reduction makes at most as many oracle queries as the adversary.
theorem isQueryBounded_leftQueries : ∀ {n : ℕ} {c : OracleComp (M × M) C α},
    IsQueryBounded n c → IsQueryBounded n (leftQueries c)
  | _, .pure _, _ => trivial
  | 0, .liftBind _ _, hc => hc.elim
  | _ + 1, .liftBind _ _, hc => by
    rw [leftQueries]
    exact isQueryBounded_liftBind fun c => isQueryBounded_leftQueries (hc c)

theorem isQueryBoundedWith_splitAt [Inhabited M] {i : ℕ} :
    ∀ {n j : ℕ} {c : OracleComp (M × M) C α}, IsQueryBounded n c →
      IsQueryBoundedWith (fun out l => ∀ ch, IsQueryBounded l (out.2 ch)) n (splitAt i j c)
  | _, _, .pure _, _ => by
    rw [splitAt]
    exact fun _ => trivial
  | 0, _, .liftBind _ _, hc => hc.elim
  | n + 1, j, .liftBind m k, hc => by
    rw [splitAt]
    split_ifs
    · exact fun c => isQueryBoundedWith_splitAt (hc c)
    · exact fun ch => (isQueryBounded_leftQueries (hc ch)).mono (Nat.le_succ n)

theorem toCPA_queryBounded [Inhabited M] {B : LRCPAAdversary M C R} {q : ℕ}
    (hB : B.QueryBounded q) (t : ℕ) [NeZero t] : (B.toCPA t).QueryBounded q :=
  fun ω => isQueryBoundedWith_splitAt (hB ω.1)

-- The hybrid experiment: the queries numbered below `s` are answered with their right messages,
-- the others with their left ones.
noncomputable def hybridExp (S : SymmEncScheme M K C) (B : LRCPAAdversary M C R) (s : ℕ) :
    PMF Bool :=
  S.gen.bind fun k => B.coins.bind fun r => evalPMF (S.enc k) (hybridQueries s 0 (B.run r))

theorem hybridExp_zero (S : SymmEncScheme M K C) (B : LRCPAAdversary M C R) :
    hybridExp S B 0 = lrCpaExp S B false := by
  unfold hybridExp lrCpaExp
  congr 1
  funext k
  congr 1
  funext r
  rw [hybridQueries_of_le _ le_rfl, evalPMF_leftQueries]
  rfl

theorem hybridExp_of_queryBounded (S : SymmEncScheme M K C) {B : LRCPAAdversary M C R} {q : ℕ}
    (hB : B.QueryBounded q) {t : ℕ} (hqt : q ≤ t) : hybridExp S B t = lrCpaExp S B true := by
  unfold hybridExp lrCpaExp
  congr 1
  funext k
  congr 1
  funext r
  rw [evalPMF_hybridQueries_of_isQueryBounded _ (hB r) (by omega)]
  rfl

-- With challenge bit `b`, the CPA experiment of the hybrid reduction averages the hybrid
-- experiments `i + 1` (for `b = true`) or `i` (for `b = false`) over a uniform index `i < t`.
theorem cpaExp_toCPA [Inhabited M] (S : SymmEncScheme M K C) (B : LRCPAAdversary M C R) (t : ℕ)
    [NeZero t] (b : Bool) :
    cpaExp S (B.toCPA t) b = (U (Fin t)).bind fun i => hybridExp S B (if b then i + 1 else i) := by
  have hcomm : ((U (Fin t)).bind fun i => hybridExp S B (if b then i + 1 else i)) =
      S.gen.bind fun k => B.coins.bind fun r => (U (Fin t)).bind fun i =>
        evalPMF (S.enc k) (hybridQueries (if b then (i : ℕ) + 1 else i) 0 (B.run r)) := by
    unfold hybridExp
    rw [PMF.bind_comm]
    congr 1
    funext k
    rw [PMF.bind_comm]
  rw [hcomm]
  unfold cpaExp
  congr 1
  funext k
  rw [toCPA, PMF.bind_bind]
  congr 1
  funext r
  rw [PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun i => ?_)
  exact evalPMF_splitAt (S.enc k) b (B.run r) (Nat.zero_le _)

-- The hybrid argument, exactly: for an adversary making at most `q ≤ t` queries, its
-- multi-challenge advantage is `2 t` times the CPA advantage of the hybrid reduction.
theorem advantage_lrCpaExp_eq [Inhabited M] (S : SymmEncScheme M K C)
    {B : LRCPAAdversary M C R} {q : ℕ} (hB : B.QueryBounded q) {t : ℕ} [NeZero t] (hqt : q ≤ t) :
    advantage (lrCpaExp S B false) (lrCpaExp S B true) = 2 * t * cpaAdvantage S (B.toCPA t) := by
  have ht : (t : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne t
  rw [cpaAdvantage_eq, cpaExp_toCPA, cpaExp_toCPA]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [advantage_comm ((U (Fin t)).bind fun i => hybridExp S B ((i : ℕ) + 1)),
    advantage_hybrid_uniform (hybridExp S B), hybridExp_zero, hybridExp_of_queryBounded S hB hqt]
  field_simp

end LRCPAAdversary

-- The bound of the reduction in terms of the CPA advantage of its hybrid reduction.
theorem RepeatAdversary.winProb_repeatGame_le_cpaAdvantage [Fintype M] [Inhabited M]
    [DecidableEq C] (S : SymmEncScheme M K C) (hS : S.Correct) {A : RepeatAdversary M C R}
    {q : ℕ} (hA : A.QueryBounded q) (t : ℕ) [NeZero t] (hqt : q ≤ t) :
    winProb (repeatGame S A) ≤
      2 * t * cpaAdvantage S ((A.toLRCPA q).toCPA t) + q * (q - 1) / (2 * Fintype.card M) := by
  rw [← LRCPAAdversary.advantage_lrCpaExp_eq S (toLRCPA_queryBounded hA) hqt]
  exact winProb_repeatGame_le S hS hA

/-! ### Families of ciphers on messages of `ℓ n` bits -/

-- There are `2 ^ n` messages of `n` bits.
private theorem card_bitVec (n : ℕ) : (Fintype.card (BitVec n) : ℝ) = 2 ^ n := by
  rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec, Nat.cast_pow, Nat.cast_ofNat]

private theorem choose_two_div (q n : ℕ) :
    (q : ℝ) * (q - 1) / (2 * Fintype.card (BitVec n)) = q.choose 2 / 2 ^ n := by
  rw [card_bitVec, Nat.cast_choose_two]
  ring

-- A polynomial with natural coefficients is eventually below a power of its argument.
private theorem exists_eval_le_pow (p : Polynomial ℕ) :
    ∃ N d : ℕ, ∀ n, N ≤ n → ((p.eval n : ℕ) : ℝ) ≤ (n : ℝ) ^ d := by
  refine ⟨max 1 (p.eval 1), p.natDegree + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_left hn
  have hnp : p.eval 1 ≤ n := le_of_max_le_right hn
  have key : p.eval n ≤ p.eval 1 * n ^ p.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range (x := 1), Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [one_pow, mul_one]
    exact Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hn1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  have h : p.eval n ≤ n ^ (p.natDegree + 1) :=
    key.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ hnp)
  exact_mod_cast h

-- The asymptotic statement, for admissible classes of adversaries given as parameters.
theorem asymptoticallySecure_repeatGame {ℓ : ℕ → ℕ} {K C R : ℕ → Type*}
    [∀ n, DecidableEq (C n)] (S : (n : ℕ) → SymmEncScheme (BitVec (ℓ n)) (K n) (C n))
    (hS : ∀ n, (S n).Correct) (hℓ : NegligibleAdv fun n => 1 / 2 ^ ℓ n)
    (AdmRep : ((n : ℕ) → RepeatAdversary (BitVec (ℓ n)) (C n) (R n)) → Prop)
    (AdmCPA : ((n : ℕ) → CPAAdversary (BitVec (ℓ n)) (C n) ((R n × (ℕ → BitVec (ℓ n))) × ℕ)) →
      Prop)
    (hred : ∀ A, AdmRep A → ∃ p : Polynomial ℕ, (∀ n, (A n).QueryBounded (p.eval n)) ∧
      AdmCPA fun n => ((A n).toLRCPA (p.eval n)).toCPA (p.eval n + 1))
    (hsec : AsymptoticallySecure (fun n H => cpaAdvantage (S n) H) AdmCPA) :
    AsymptoticallySecure (fun n A => winProb (repeatGame (S n) A)) AdmRep := by
  intro A hA
  obtain ⟨p, hp, hadm⟩ := hred A hA
  have hH := hsec _ hadm
  obtain ⟨N₁, d₁, h₁⟩ := exists_eval_le_pow (2 * (p + 1))
  obtain ⟨N₂, d₂, h₂⟩ := exists_eval_le_pow (p ^ 2)
  have hneg := (hH.mul_of_poly_bound (g := fun n => 2 * (((p.eval n : ℕ) : ℝ) + 1)) (d := d₁)
    ⟨N₁, fun n hn => ⟨by positivity, by simpa using h₁ n hn⟩⟩).add
    (hℓ.mul_of_poly_bound (g := fun n => ((p.eval n : ℕ) : ℝ) ^ 2) (d := d₂)
      ⟨N₂, fun n hn => ⟨by positivity, by simpa using h₂ n hn⟩⟩)
  refine hneg.mono fun n => ?_
  have hb := RepeatAdversary.winProb_repeatGame_le_cpaAdvantage (S n) (hS n) (hp n)
    (p.eval n + 1) (Nat.le_succ _)
  rw [choose_two_div] at hb
  have hq : ((p.eval n).choose 2 : ℝ) / 2 ^ ℓ n ≤ ((p.eval n : ℕ) : ℝ) ^ 2 * (1 / 2 ^ ℓ n) := by
    rw [mul_one_div]
    gcongr
    rw [Nat.cast_choose_two]
    nlinarith [sq_nonneg ((p.eval n : ℕ) : ℝ), Nat.cast_nonneg (α := ℝ) (p.eval n)]
  simp only [Pi.add_apply]
  push_cast at hb
  linarith

-- The instance for adversaries making polynomially many queries.
theorem asymptoticallySecure_repeatGame_of_polyQueryCPASecure {ℓ : ℕ → ℕ} {K C R : ℕ → Type*}
    [∀ n, DecidableEq (C n)] [∀ n, Nonempty (R n)]
    (S : (n : ℕ) → SymmEncScheme (BitVec (ℓ n)) (K n) (C n)) (hS : ∀ n, (S n).Correct)
    (hℓ : NegligibleAdv fun n => 1 / 2 ^ ℓ n)
    (hsec : PolyQueryCPASecure S fun n => (R n × (ℕ → BitVec (ℓ n))) × ℕ) :
    AsymptoticallySecure (Adv := fun n => RepeatAdversary (BitVec (ℓ n)) (C n) (R n))
      (fun n A => winProb (repeatGame (S n) A))
      (PolyQueryBounded fun _ q A => A.QueryBounded q) :=
  asymptoticallySecure_repeatGame S hS hℓ _ _
    (fun _ hA => hA.elim fun p hp => ⟨p, hp, p, fun n =>
      LRCPAAdversary.toCPA_queryBounded (RepeatAdversary.toLRCPA_queryBounded (hp n)) _⟩) hsec

/-- **CPA-secure ciphers rarely repeat ciphertexts** (Boneh and Shoup, Exercise 5.12).

1. Let `S` be a correct (`SymmEncScheme.Correct`) private-key encryption scheme on the `n`-bit
   messages `BitVec n`, with keys in any type and ciphertexts in a type with decidable equality,
   and let `A` be a repeated-ciphertext adversary (`RepeatAdversary`), with coins in any type,
   making at most `q` encryption queries along every path. Then the probability that `A` obtains
   two equal ciphertexts in the repeated-ciphertext game `repeatGame` is at most
   `CPAadv[B] + C(q, 2) / 2 ^ n`. Here `B = A.toLRCPA q` is the reduction that draws `q`
   independent uniform `n`-bit messages `ρ 0, …, ρ (q - 1)` up front, answers the query of `A`
   number `j`, a message `m`, by the left-or-right query `(m, ρ j)`, and outputs `0` iff two of the
   answers are equal; and `CPAadv[B] = |Pr[W₀] - Pr[W₁]|` is its advantage in the
   multi-challenge left-or-right CPA experiment `lrCpaExp` (Attack Game 5.2), `W_b` being the
   event that `B` outputs `1` in Experiment `b`.
2. Let `S n` be a correct private-key encryption scheme on the `ℓ n`-bit messages `BitVec (ℓ n)`
   for every `n`, with keys in any types and ciphertexts of decidable equality, such that
   `2 ^ (-ℓ n)` is negligible (`NegligibleAdv`). Let a class of admissible families of
   repeated-ciphertext adversaries with coins in `R n` and a class of admissible families of CPA
   adversaries (`CPAAdversary`) with coins in `(R n × (ℕ → BitVec (ℓ n))) × ℕ` be given such that
   every admissible family `A` of repeated-ciphertext adversaries has a polynomial `p` with natural
   coefficients for which every `A n` makes at most `p n` queries along every path and the family
   of the hybrid reductions `((A n).toLRCPA (p n)).toCPA (p n + 1)` (`LRCPAAdversary.toCPA`) is
   admissible. If every admissible family of CPA adversaries has negligible CPA advantage
   (`cpaAdvantage`, the guessing advantage in the CPA indistinguishability experiment `cpaGame`),
   then every admissible family of repeated-ciphertext adversaries obtains two equal ciphertexts
   with negligible probability.

Exercise 5.12 asks for the bound `2 ε` in place of the bound of part 1, `ε` being the CPA
advantage of a reduction built from `A`.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Exercise 5.12 and Section 5.3, Attack Game 5.2. -/
theorem cpa_rarely_repeats :
    (∀ {n : ℕ} {K : Type u₁} {C : Type u₂} {R : Type u₃} [DecidableEq C]
      (S : SymmEncScheme (BitVec n) K C), S.Correct →
      ∀ (A : RepeatAdversary (BitVec n) C R) (q : ℕ), A.QueryBounded q →
        winProb (repeatGame S A) ≤
          advantage (lrCpaExp S (A.toLRCPA q) false) (lrCpaExp S (A.toLRCPA q) true) +
            q.choose 2 / 2 ^ n) ∧
    ∀ {ℓ : ℕ → ℕ} {K : ℕ → Type u₁} {C : ℕ → Type u₂} {R : ℕ → Type u₃}
      [∀ n, DecidableEq (C n)] (S : (n : ℕ) → SymmEncScheme (BitVec (ℓ n)) (K n) (C n)),
      (∀ n, (S n).Correct) →
      NegligibleAdv (fun n => 1 / 2 ^ ℓ n) →
      ∀ (AdmRep : ((n : ℕ) → RepeatAdversary (BitVec (ℓ n)) (C n) (R n)) → Prop)
        (AdmCPA :
          ((n : ℕ) → CPAAdversary (BitVec (ℓ n)) (C n) ((R n × (ℕ → BitVec (ℓ n))) × ℕ)) → Prop),
        (∀ A, AdmRep A → ∃ p : Polynomial ℕ, (∀ n, (A n).QueryBounded (p.eval n)) ∧
          AdmCPA fun n => ((A n).toLRCPA (p.eval n)).toCPA (p.eval n + 1)) →
        AsymptoticallySecure (fun n H => cpaAdvantage (S n) H) AdmCPA →
        AsymptoticallySecure (fun n A => winProb (repeatGame (S n) A)) AdmRep :=
  ⟨fun S hS A q hA => by
    simpa [choose_two_div] using RepeatAdversary.winProb_repeatGame_le S hS hA,
    fun S hS hℓ AdmRep AdmCPA hred hsec =>
      asymptoticallySecure_repeatGame S hS hℓ AdmRep AdmCPA hred hsec⟩

end Cslib.Crypto.Framework
