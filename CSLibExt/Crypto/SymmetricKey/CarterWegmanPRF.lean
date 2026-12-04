/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Games
public import CSLibExt.Crypto.SymmetricKey.PRF

/-!
# The Carter–Wegman MAC from a pseudorandom function: the PRF step

The Carter–Wegman MAC (Boneh and Shoup, Section 7.4) tags a message `m` under the key `(k₁, k₂)`
with `(r, H(k₁, m) + F(k₂, r))` for a fresh uniform randomizer `r`, where `H` is a keyed hash and
`F` a keyed function into an abelian group. It is a randomized MAC, so its security notion is
the strong forgery experiment, Boneh and Shoup's Attack Game 6.1 (`Framework.macStrongGame`).
This file defines the MAC and proves the first step of the proof of Boneh and Shoup's
Theorem 7.9, which replaces `F` by a truly random function at the cost of a PRF advantage.

* The transcript wrapper `OracleComp.withLog` and eager sampling with transcripts
  (`OracleComp.map_evalLog_eq_runTape`, both in `CSLibExt.Crypto.Framework.Oracle`) turn the
  run of a forger making at most `q` queries on every path against fresh uniform randomness
  per query, as `evalLog` runs it, into a run on a uniform tape `Fin q → Rnd` drawn up front
  (`OracleComp.runTape`): the uniform tape is what a PRF adversary with finite uniform coins
  can carry.
* `CarterWegman.carterWegman H F`: the MAC, with `CarterWegman.carterWegman_correct`.
* `CarterWegman.prfReduction H Q forge` is the PRF adversary `B_F` of the proof. With coins
  `(k₁, s, ρ)` it runs the forger on `s`, answers the `i`-th tagging query `m` with
  `(ρᵢ, H(k₁, m) + O(ρᵢ))` by querying its oracle `O` at `ρᵢ`. One oracle query is made per
  answered tagging query. If the forger returns a candidate within budget, one further query
  checks it; if it requests another tag after the tape is exhausted, the reduction returns
  `false` without that check. It makes at most `Q + 1` queries
  (`CarterWegman.isQueryBounded_prfReduction`).
* `CarterWegman.macStrongGame_carterWegman_eq_prfReal`: for a forger with uniform coins and at
  most `Q` tagging queries, the strong forgery experiment is the real world of the PRF experiment
  for `B_F` (Game 0 of the proof, equation (7.25)).
* `CarterWegman.advantage_macStrongGame_carterWegman_eq_prfAdvantage` is equation (7.26): the
  forgery probabilities against the MAC built from `F` and against the MAC built from a truly
  random function, the key being the function itself, differ by exactly the PRF advantage of
  `B_F` against `F`.

**Not in this file.** The rest of the proof of Theorem 7.9 (the forgetful gnome of Game 2, the
`Q² / (2 |R|)` randomizer-collision term, the DUF adversary `B_H` and the `1 / |T|` term), the
bound (7.24) itself, and the nonce-based Theorem 7.10. The difference-unpredictability
experiment those steps use, Attack Game 7.3, is not defined here.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Section 6.1 (Attack Game 6.1), Section 7.4 (the Carter–Wegman MAC, Theorem 7.9 and its proof,
  equations (7.25) and (7.26)).
-/

@[expose] public section

namespace Cslib.Crypto.CarterWegman

open Cslib.Crypto.Framework
open Cslib.Probability.PMF (uniformOfFintype)

/-- **The Carter–Wegman MAC** (Boneh and Shoup, Section 7.4). For a keyed hash `H` and a keyed
function `F` with values in an abelian group `T`, the key is a uniform pair `(k₁, k₂)`; the tag of
a message `m` is `(r, H(k₁, m) + F(k₂, r))` for a fresh uniform randomizer `r`; and a tag `(r, v)`
verifies for `m` when `v = H(k₁, m) + F(k₂, r)`. -/
noncomputable def carterWegman {KH KF M R T : Type*} [Fintype KH] [Nonempty KH] [Fintype KF]
    [Nonempty KF] [Fintype R] [Nonempty R] [AddCommGroup T] [DecidableEq T] (H : KH → M → T)
    (F : KF → R → T) : MACScheme M (KH × KF) (R × T) where
  gen := uniformOfFintype (KH × KF)
  tag k m := (uniformOfFintype R).map fun r => (r, H k.1 m + F k.2 r)
  verify k m t := decide (t.2 = H k.1 m + F k.2 t.1)

/-- **Correctness of the Carter–Wegman MAC**: every honest tag verifies. -/
theorem carterWegman_correct {KH KF M R T : Type*} [Fintype KH] [Nonempty KH] [Fintype KF]
    [Nonempty KF] [Fintype R] [Nonempty R] [AddCommGroup T] [DecidableEq T] (H : KH → M → T)
    (F : KF → R → T) : (carterWegman H F).Correct := by
  intro k _ m t ht
  simp only [carterWegman, PMF.mem_support_map_iff] at ht
  obtain ⟨r, _, rfl⟩ := ht
  simp [carterWegman]

/-- **The PRF adversary `B_F`** (Boneh and Shoup, proof of Theorem 7.9, Games 0 and 1). Let
`forge` be a forger against the Carter–Wegman MAC with coins in `S`, and `Q` a query budget. With
coins `(k₁, s, ρ)`, a hash key, the forger's coins and `Q` randomizers, and oracle access to a
function `O : R → T`, the adversary runs `forge s` and answers its `i`-th tagging query `m` by
querying `O` at `ρᵢ` and returning `(ρᵢ, H(k₁, m) + O(ρᵢ))`. When the forger outputs
`(m, (r, v))`, it queries `O` at `r` and outputs `true` exactly when `v = H(k₁, m) + O(r)` and
`(m, (r, v))` is not among the signed pairs. A forger that asks more than `Q` tagging queries is
stopped, and the output is `false`. -/
def prfReduction {KH M R T S : Type*} [DecidableEq M] [DecidableEq R] [Add T] [DecidableEq T]
    (H : KH → M → T) (Q : ℕ) (forge : S → OracleComp M (R × T) (M × (R × T)))
    (ω : KH × S × (Fin Q → R)) : OracleComp R T Bool :=
  OracleComp.simTape
    (fun m r => (.liftBind r fun y => .pure (r, H ω.1 m + y) : OracleComp R T (R × T)))
    false
    (fun p _ _ => .liftBind p.1.2.1 fun y =>
      .pure (decide (p.1.2.2 = H ω.1 p.1.1 + y) && decide (p.1 ∉ p.2)))
    (OracleComp.withLog [] (forge ω.2.1)) Q ω.2.2

/-- Simulation on a tape of length `n` makes at most `n + 1` queries. -/
private theorem isQueryBounded_simTape_aux {KH M R T : Type*} [DecidableEq M] [DecidableEq R]
    [Add T] [DecidableEq T] (H : KH → M → T) (k1 : KH) :
    ∀ (n : ℕ) (c : OracleComp M (R × T) ((M × (R × T)) × List (M × (R × T))))
      (ρ : Fin n → R),
      FreeM.IsQueryBounded (n + 1) (OracleComp.simTape
        (fun m r => (.liftBind r fun y => .pure (r, H k1 m + y) : OracleComp R T (R × T)))
        false
        (fun p _ _ => .liftBind p.1.2.1 fun y =>
          .pure (decide (p.1.2.2 = H k1 p.1.1 + y) && decide (p.1 ∉ p.2)))
        c n ρ) := by
  intro n
  induction n with
  | zero =>
    intro c ρ
    cases c with
    | pure a => exact FreeM.isQueryBounded_liftBind (fun _ => trivial)
    | liftBind m k => exact trivial
  | succ n ih =>
    intro c ρ
    cases c with
    | pure a => exact FreeM.isQueryBounded_liftBind (fun _ => trivial)
    | liftBind m k =>
      apply FreeM.isQueryBounded_bind
      intro y
      exact ih _ _

/-- **`B_F` makes at most `Q + 1` queries**: for every forger, the PRF adversary makes one
oracle query per answered tagging query. If the forger returns a candidate within budget,
one further query checks it; if it requests another tag after the tape is exhausted, the
reduction returns `false` without that check. The query count is the only cost the framework
measures: `OracleComp` has no running time, so Boneh and Shoup's requirement that the
reduction be an elementary wrapper is rendered by this bound and the form of the reduction. -/
theorem isQueryBounded_prfReduction {KH M R T S : Type*} [DecidableEq M] [DecidableEq R]
    [Add T] [DecidableEq T] (H : KH → M → T) (Q : ℕ)
    (forge : S → OracleComp M (R × T) (M × (R × T))) (ω : KH × S × (Fin Q → R)) :
    FreeM.IsQueryBounded (Q + 1) (prfReduction H Q forge ω) := by
  exact isQueryBounded_simTape_aux H ω.1 Q _ _

/-- **Game 0 is the real world of `B_F`** (Boneh and Shoup, proof of Theorem 7.9, equation
(7.25) and the first half of (7.26)). For a forger `A` against the Carter–Wegman MAC with uniform
coins on a finite nonempty type `S` that makes at most `Q` tagging queries, the strong forgery
experiment (Attack Game 6.1) has the same distribution as the real world of the PRF experiment
for `F` with the PRF adversary `prfReduction H Q A.forge`. -/
theorem macStrongGame_carterWegman_eq_prfReal {KH KF M R T S : Type*} [Fintype KH]
    [Nonempty KH] [Fintype KF] [Nonempty KF] [Fintype R] [Nonempty R] [DecidableEq R]
    [AddCommGroup T] [DecidableEq T] [DecidableEq M] [Fintype S] [Nonempty S] (H : KH → M → T)
    (F : KF → R → T) (Q : ℕ) (A : MACForger M (R × T) S)
    (hcoins : A.coins = uniformOfFintype S) (hA : A.QueryBounded Q) :
    macStrongGame (carterWegman H F) A = PRF.prfReal F (prfReduction H Q A.forge) := by
  have htape : ∀ (k : KH × KF) (s : S),
      PMF.map (fun p : (M × (R × T)) × List (M × (R × T)) =>
          decide (p.1.2.2 = H k.1 p.1.1 + F k.2 p.1.2.1) && decide (p.1 ∉ p.2))
        (OracleComp.evalLog (fun m => PMF.map (fun r => (r, H k.1 m + F k.2 r))
          (uniformOfFintype R)) (A.forge s)) =
      PMF.map (fun ρ : Fin Q → R => OracleComp.runTape (fun m r => (r, H k.1 m + F k.2 r))
          false
          (fun a _ _ => decide (a.1.2.2 = H k.1 a.1.1 + F k.2 a.1.2.1) && decide (a.1 ∉ a.2))
          (OracleComp.withLog [] (A.forge s)) Q ρ)
        (uniformOfFintype (Fin Q → R)) :=
    fun k s => OracleComp.map_evalLog_eq_runTape _ _ false (hA s)
  have hrun : ∀ (k1 : KH) (k2 : KF) (s : S) (ρ : Fin Q → R),
      OracleComp.runTape (fun m r => (r, H k1 m + F k2 r)) false
        (fun a _ _ => decide (a.1.2.2 = H k1 a.1.1 + F k2 a.1.2.1) && decide (a.1 ∉ a.2))
        (OracleComp.withLog [] (A.forge s)) Q ρ =
      OracleComp.run (F k2) (prfReduction H Q A.forge (k1, s, ρ)) := by
    intro k1 k2 s ρ
    unfold prfReduction
    rw [OracleComp.run_simTape]
    rfl
  simp only [macStrongGame, carterWegman, hcoins, PRF.prfReal, htape]
  conv_lhs => simp only [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.bind_bind,
    PMF.bind_map]
  conv_lhs => rw [PMF.bind_comm]
  conv_rhs => simp only [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind,
    PMF.map_comp]
  simp only [Function.comp_apply]
  congr 1
  funext k2
  congr 1
  funext k1
  congr 1
  funext s
  congr 1
  funext ρ
  exact hrun k1 k2 s ρ

/-- **The PRF step** (Boneh and Shoup, proof of Theorem 7.9, equation (7.26)). For a forger `A`
with uniform coins on a finite nonempty type that makes at most `Q` tagging queries, the
advantage between the strong forgery experiments against the Carter–Wegman MAC built from `F`
(Game 0) and against the one built from a truly random function `f : R → T`, which serves as
its own key (Game 1), equals the PRF advantage of `prfReduction H Q A.forge` against `F`. -/
theorem advantage_macStrongGame_carterWegman_eq_prfAdvantage {KH KF M R T S : Type*}
    [Fintype KH] [Nonempty KH] [Fintype KF] [Nonempty KF] [Fintype R] [Nonempty R]
    [DecidableEq R] [Fintype T] [AddCommGroup T] [DecidableEq T] [DecidableEq M] [Fintype S]
    [Nonempty S] (H : KH → M → T) (F : KF → R → T) (Q : ℕ) (A : MACForger M (R × T) S)
    (hcoins : A.coins = uniformOfFintype S) (hA : A.QueryBounded Q) :
    advantage (macStrongGame (carterWegman H F) A)
        (macStrongGame (carterWegman H fun f : R → T => f) A) =
      PRF.prfAdvantage F (prfReduction H Q A.forge) := by
  have h0 := macStrongGame_carterWegman_eq_prfReal H F Q A hcoins hA
  have h1 := macStrongGame_carterWegman_eq_prfReal H (fun f : R → T => f) Q A hcoins hA
  have hRand : PRF.prfReal (fun f : R → T => f) (prfReduction H Q A.forge) =
      PRF.prfRand (prfReduction H Q A.forge) := rfl
  rw [h0, h1, hRand]
  rfl

end Cslib.Crypto.CarterWegman
