/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Games

/-!
# Counter-stateful MACs from nonce-based MACs

A nonce-based MAC, tagging and verifying a message together with a nonce, gives a stateful MAC
that uses a counter as the nonce: the `i`-th signing query `m` is answered by `(i, S(k, m, i))`.
A forgery against the stateful MAC is turned into a forgery against the nonce-based MAC, by
answering the forger's signing queries at the successive counter values.

## Main definitions

* `Cslib.Crypto.CounterStatefulMAC.counterQueries`: answering signing queries at successive
  counter values.
* `Cslib.Crypto.CounterStatefulMAC.counterReduction`: the reduction to the nonce-based MAC.
* `Cslib.Crypto.CounterStatefulMAC.counterGame`: the counter-stateful forgery experiment.
* `Cslib.Crypto.CounterStatefulMAC.NonceRespecting`: forgers that never repeat a nonce.

## Main results

* `Cslib.Crypto.CounterStatefulMAC.counterStatefulMAC_secure`: the counter-stateful MAC is as
  secure as the nonce-based MAC.

## Implementation notes

The reduction answers the `i`-th signing query of the forger at the nonce `i`, so its nonces are
`0, 1, 2, …` and never repeat, and it asks as many queries as the forger. On each run, a forgery
`(m, (i, t))` of the counter game that wins, with `m` never signed, is the forgery `((m, i), t)` of
the nonce-based game, and `(m, i)` was never a signing query, so it wins there too.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
  Section 7.5 (nonce-based MACs, Attack Game 7.4, pp. 273–274).
-/

@[expose] public section

namespace Cslib.Crypto.CounterStatefulMAC

open Cslib.Crypto.Framework

/-- Starting at the supplied counter `i`, return `i` with the tag and advance to `i + 1`. The
counter game starts at zero. -/
def counterQueries {M T α : Type*} :
    ℕ → OracleComp M (ℕ × T) α → OracleComp (M × ℕ) T α
  | _, .pure a => .pure a
  | i, .liftBind m next =>
    .liftBind (m, i) fun t => counterQueries (i + 1) (next (i, t))

/-- A stateful forgery `(m, (i, t))` becomes the nonce-based forgery `((m, i), t)`.
The reduction preserves the adversary's coins. -/
def counterReduction {M T R : Type*} (A : MACForger M (ℕ × T) R) :
    MACForger (M × ℕ) T R where
  coins := A.coins
  forge r := PFunctor.FreeM.bind (counterQueries 0 (A.forge r)) fun out =>
    .pure ((out.1, out.2.1), out.2.2)

/-- The counter-stateful MAC forgery experiment. At counter `i`, the signing oracle samples
`t` from `S.tag k (m, i)`, returns `(i, t)`, and increments the counter. Verification of
`(i, t)` uses `S.verify k (m, i) t`; a winning message must never have been signed. -/
noncomputable def counterGame {M K T R : Type*} [DecidableEq M]
    (S : MACScheme (M × ℕ) K T) (A : MACForger M (ℕ × T) R) : PMF Bool :=
  S.gen.bind fun k => A.coins.bind fun r =>
    (OracleComp.evalLog (S.tag k) (counterQueries 0 (A.forge r))).map fun p =>
      S.verify k (p.1.1, p.1.2.1) p.1.2.2 &&
        decide (p.1.1 ∉ p.2.map fun entry => entry.1.1)

/-- Every supported signing transcript has distinct nonces. Repeated queries are not
aborted: nonce-respecting security restricts the adversaries. -/
def NonceRespecting {M K T R : Type*} (S : MACScheme (M × ℕ) K T)
    (A : MACForger (M × ℕ) T R) : Prop :=
  ∀ k ∈ S.gen.support, ∀ r ∈ A.coins.support,
    ∀ p ∈ (OracleComp.evalLog (S.tag k) (A.forge r)).support,
      (p.2.map fun entry => entry.1.2).Nodup

/-! ### The reduction -/

section Reduction

variable {M T R : Type*}

/-- Running a computation followed by a pure map records the same transcript and maps the
output. -/
private theorem evalLog_bind_pure {X Y α β : Type*} (O : X → PMF Y) (f : α → β) :
    ∀ c : OracleComp X Y α, OracleComp.evalLog O (PFunctor.FreeM.bind c fun a => .pure (f a)) =
      (OracleComp.evalLog O c).map fun p => (f p.1, p.2)
  | .pure a => by
    simp [PFunctor.FreeM.bind, PMF.pure_map]
  | .liftBind x k => by
    simp only [PFunctor.FreeM.bind, OracleComp.evalLog_liftBind, PMF.map_bind, PMF.map_comp,
      evalLog_bind_pure O f (k _)]
    rfl

/-- Started at counter `i`, the signing queries carry the nonces `i, i + 1, …` in order. -/
private theorem nonces_counterQueries {α : Type*} (O : M × ℕ → PMF T) :
    ∀ (i : ℕ) (c : OracleComp M (ℕ × T) α),
      ∀ p ∈ (OracleComp.evalLog O (counterQueries i c)).support,
        (p.2.map fun entry => entry.1.2) = List.range' i p.2.length
  | i, .pure a, p, hp => by
    simp only [counterQueries, OracleComp.evalLog_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hp
    simp [hp]
  | i, .liftBind m next, p, hp => by
    simp only [counterQueries, OracleComp.evalLog_liftBind, PMF.mem_support_bind_iff,
      PMF.support_map, Set.mem_image] at hp
    obtain ⟨t, -, p', hp', rfl⟩ := hp
    simp only [List.map_cons, List.length_cons, List.range'_succ]
    rw [nonces_counterQueries O (i + 1) (next (i, t)) p' hp']

/-- The counter adds no signing query. -/
private theorem isQueryBounded_counterQueries {α : Type*} :
    ∀ {q : ℕ} (i : ℕ) (c : OracleComp M (ℕ × T) α), FreeM.IsQueryBounded q c →
      FreeM.IsQueryBounded q (counterQueries i c)
  | _, _, .pure _, _ => trivial
  | 0, _, .liftBind _ _, hc => hc.elim
  | _ + 1, i, .liftBind _ next, hc => fun t =>
    isQueryBounded_counterQueries (i + 1) (next (i, t)) (hc (i, t))

/-- The reduction makes as many signing queries as the forger. -/
private theorem queryBounded_counterReduction {q : ℕ} {A : MACForger M (ℕ × T) R}
    (hA : A.QueryBounded q) : (counterReduction A).QueryBounded q := fun r =>
  FreeM.isQueryBounded_bind <|
    FreeM.IsQueryBoundedWith.mono (fun _ _ _ => FreeM.isQueryBounded_pure _ _)
      (isQueryBounded_counterQueries 0 (A.forge r) (hA r))

/-- The reduction's signing transcript is the counter game's. -/
private theorem evalLog_counterReduction (O : M × ℕ → PMF T)
    (A : MACForger M (ℕ × T) R) (r : R) :
    OracleComp.evalLog O ((counterReduction A).forge r) =
      (OracleComp.evalLog O (counterQueries 0 (A.forge r))).map
        fun p => (((p.1.1, p.1.2.1), p.1.2.2), p.2) :=
  evalLog_bind_pure O _ _

/-- The reduction never repeats a nonce. -/
private theorem nonceRespecting_counterReduction {K : Type*} (S : MACScheme (M × ℕ) K T)
    (A : MACForger M (ℕ × T) R) : NonceRespecting S (counterReduction A) := by
  intro k _ r _ p hp
  rw [evalLog_counterReduction, PMF.support_map] at hp
  obtain ⟨p', hp', rfl⟩ := hp
  rw [nonces_counterQueries _ 0 _ p' hp']
  exact List.nodup_range'

/-- A forgery of the counter game is a forgery of the nonce-based game on the same run: a message
never signed was never signed at any nonce. -/
private theorem winProb_counterGame_le {K : Type*} [DecidableEq M] (S : MACScheme (M × ℕ) K T)
    (A : MACForger M (ℕ × T) R) :
    winProb (counterGame S A) ≤ macAdvantage S (counterReduction A) := by
  rw [macAdvantage, winProb, winProb]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [counterGame, macGame, evalLog_counterReduction, PMF.map_comp]
  simp only [PMF.bind_apply, PMF.map_apply]
  refine tsum_le_tsum fun k => mul_le_mul_right (tsum_le_tsum fun r =>
    mul_le_mul_right (tsum_le_tsum fun p => ?_) _) _
  by_cases hw : (S.verify k (p.1.1, p.1.2.1) p.1.2.2 &&
      decide (p.1.1 ∉ p.2.map fun entry => entry.1.1)) = true
  · rw [Bool.and_eq_true, decide_eq_true_iff] at hw
    have hfresh : (p.1.1, p.1.2.1) ∉ p.2.map Prod.fst := fun hmem => by
      obtain ⟨e, he, hee⟩ := List.mem_map.1 hmem
      exact hw.2 (List.mem_map.2 ⟨e, he, congrArg Prod.fst hee⟩)
    simp [hw.1, hw.2, hfresh]
  · simp only [Function.comp_apply]
    rw [ite_eq_right (by rw [eq_comm]; simpa using hw)]
    exact zero_le

end Reduction

/-- **Counter-stateful MACs from nonce-based MACs.** A nonce-based MAC is represented by
`MACScheme (M × ℕ) K T`, with the nonce supplied explicitly to tagging and verification.
If its forgery probability is at most `ε` for admissible nonce-respecting adversaries making
at most `q` signing queries, the counter-stateful construction has forgery probability at most
`ε` for any `q`-query adversary whose `counterReduction` is admissible.

Signing starts at zero, returns `(i, S(k, m, i))`, and increments the unbounded natural counter;
verification uses `V(k, m, t, i)`. Tagging may be randomized. The nonce-based experiment is
`macGame` on message/nonce pairs; the stateful experiment retains ordinary message freshness.
The admissible class is supplied explicitly: computational security uses an efficient class
closed under this reduction, rather than identifying efficiency with a query bound.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023.
https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf -/
theorem counterStatefulMAC_secure {M K T R : Type*} [DecidableEq M]
    (S : MACScheme (M × ℕ) K T) (q : ℕ) (ε : ℝ)
    (admissible : MACForger (M × ℕ) T R → Prop)
    (hSecure : ∀ B, admissible B → B.QueryBounded q → NonceRespecting S B →
      macAdvantage S B ≤ ε)
    (A : MACForger M (ℕ × T) R) (hAdmissible : admissible (counterReduction A))
    (hQueries : A.QueryBounded q) :
    winProb (counterGame S A) ≤ ε :=
  (winProb_counterGame_le S A).trans <|
    hSecure _ hAdmissible (queryBounded_counterReduction hQueries)
      (nonceRespecting_counterReduction S A)

end Cslib.Crypto.CounterStatefulMAC

end
