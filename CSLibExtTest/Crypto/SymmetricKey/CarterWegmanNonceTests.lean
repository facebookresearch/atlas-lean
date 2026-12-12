/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.CarterWegmanNonce
public import CSLibExtTest.Crypto.SymmetricKey.CarterWegmanDUFReductionTests
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the nonce-based Carter–Wegman MAC

* **The MAC.** With the linear hash `k m` over `ZMod 5` and the keyed function that is `1` at the
  nonce `true` and `0` at `false`, the key `(2, ())` tags the message `3` with the nonce `true` by
  `2`, accepts that tag and rejects it with the nonce `false`; the MAC is correct.
* **Nonce-respecting forgers.** Remark 7.5's forger with one query and a forger with one query on
  one branch of its coins respect nonces; Exercise 7.13's forger, which asks for two tags with the
  same nonce, does not.
* **The adversaries.** `B_F` accepts Exercise 7.13's forgery for every hash key and every oracle,
  and rejects a resubmitted tagged pair, so Exercise 7.13's forgery wins Game 0 with probability
  `1`, computed in `B_F`'s real world. `B_H` turns Remark 7.5's forgery against `k + m` over
  `ZMod 3` into the triple `(0, 1, -1)`, which wins for every key, and outputs its default triple
  for a forger without queries. For a forger with two queries, `B_H` answers with fresh uniform
  tags and matches the forged nonce, not the forged message, against its transcript.
* **The difference term and the pad term.** Against `k + m` and a truly random function, Remark
  7.5's forger wins with probability `1`, which is `DUFadv[B_H, H]`, so the bound needs its
  difference term. A forger without queries wins with probability `1 / 3` while `B_H` never wins,
  so the bound `DUFadv[B_H, H] + 1 / |T|` is attained and needs its pad term.
* **Applying the bounds.** For the `1 / 5`-DUF `k m` over `ZMod 5`, every nonce-respecting forger
  wins with probability at most `2 / 5` against a truly random function, and at most its PRF
  adversary's advantage plus `2 / 5` against any keyed function when its coins are uniform; the
  computational bounds apply alike.
* **The nonce restriction is needed.** Exercise 7.13's forger wins with probability `1` against
  every hash, above the bounds `DUFadv[B_H, H] + 1 / 5` and `0 + 1 / 5 + 1 / 5` for `k m` over
  `ZMod 5`. A forger that repeats a nonce only after a tag that the scheme with the identically
  zero keyed function never gives breaks Theorem 7.10's bound against that scheme, although it
  repeats no nonce on any of the scheme's runs.
* **The uniform-coin hypothesis is needed.** A forger whose point-mass coins select a forgery
  against the identically zero keyed function wins with probability `1`, while its PRF adversary,
  which draws uniform coins, has advantage `3 / 10`, and `3 / 10 + 1 / 5 + 1 / 5 < 1`.
-/

@[expose] public section

namespace Cslib.Crypto.CarterWegman.NonceTests

open Cslib.Crypto.Framework Cslib.Crypto.CarterWegman
open Cslib.Crypto.UniversalHashing (differenceGame)
open Cslib.Crypto.PRF (prfAdvantage)
open Cslib.Probability.PMF (uniformOfFintype)

/-- A keyed function on the nonces `Bool` with values in `ZMod 5` and one key: `1` at the nonce
`true` and `0` at `false`. -/
def bitF (_ : Unit) (ν : Bool) : ZMod 5 := if ν then 1 else 0

/-- The linear hash `H(k, m) = k m` over `ZMod 3`. -/
def linHash3 (k m : ZMod 3) : ZMod 3 := k * m

/-- **Remark 7.5's forger with a nonce.** It asks for the tag `t` of the message `0` with the
nonce `false` and outputs the message `1` with the same nonce and the tag `t + 1`. -/
noncomputable def shiftNonceForger : MACForger (ZMod 3 × Bool) (ZMod 3) Unit where
  coins := uniformOfFintype Unit
  forge _ := .liftBind (0, false) fun t => .pure ((1, false), t + 1)

/-- A forger that asks no query and outputs the message `0` with the nonce `false` and the tag
`0`. -/
noncomputable def silentNonceForger : MACForger (ZMod 3 × Bool) (ZMod 3) Unit where
  coins := uniformOfFintype Unit
  forge _ := .pure ((0, false), 0)

/-- **Exercise 7.13's nonce-reuse forger.** It asks for the tags `t₀` of `0` and `t₁` of `1`, both
with the nonce `false`, and `t₂` of `0` with the nonce `true`, and outputs the message `1` with
the nonce `true` and the tag `t₁ - t₀ + t₂`, the valid tag for every hash and every keyed
function. -/
noncomputable def replayForger : MACForger (ZMod 5 × Bool) (ZMod 5) Unit where
  coins := uniformOfFintype Unit
  forge _ := .liftBind (0, false) fun t₀ => .liftBind (1, false) fun t₁ =>
    .liftBind (0, true) fun t₂ => .pure ((1, true), t₁ - t₀ + t₂)

/-- A forger that resubmits its one tagged pair, which verifies but is not a strong forgery. -/
noncomputable def resubmitForger : MACForger (ZMod 5 × Bool) (ZMod 5) Unit where
  coins := uniformOfFintype Unit
  forge _ := .liftBind (0, false) fun t => .pure ((0, false), t)

/-- The two branches of the biased forger. On `true` it asks for the tag `t` of `1` with the nonce
`false` and outputs `2` with the nonce `true` and the tag `2 t`, a valid forgery against the
linear hash with the identically zero keyed function; on `false` it asks no query and outputs
`0` with the nonce `false` and the tag `1`. -/
def biasedForge (b : Bool) : OracleComp (ZMod 5 × Bool) (ZMod 5) ((ZMod 5 × Bool) × ZMod 5) :=
  if b then .liftBind (1, false) fun t => .pure ((2, true), 2 * t) else .pure ((0, false), 1)

/-- The biased forger: `biasedForge` with point-mass coins `true`. -/
noncomputable def biasedNonceForger : MACForger (ZMod 5 × Bool) (ZMod 5) Bool where
  coins := PMF.pure true
  forge := biasedForge

/-- **A forger that respects nonces only on the runs of one scheme.** It asks for the tag `t₀` of
`0` with the nonce `false`. If `t₀ = 0`, as always against `linHash3` with the identically zero
keyed function, it asks for the tag `t₁` of `1` with the nonce `true` and outputs `2` with that
nonce and the tag `2 t₁`. Otherwise it asks for the tag `t₁` of `1` with the nonce `false` again,
learns the hash key `t₁ - t₀`, and outputs `2` with the nonce `false` and the tag
`2 (t₁ - t₀) + t₀`. -/
noncomputable def sneakyForger : MACForger (ZMod 3 × Bool) (ZMod 3) Unit where
  coins := uniformOfFintype Unit
  forge _ := .liftBind (0, false) fun t₀ =>
    if t₀ = 0 then .liftBind (1, true) fun t₁ => .pure ((2, true), 2 * t₁)
    else .liftBind (1, false) fun t₁ => .pure ((2, false), 2 * (t₁ - t₀) + t₀)

/-- A forger with two queries: it asks for the tag `t₀` of `0` with the nonce `false` and the tag
`t₁` of `2` with the nonce `true`, and outputs `1` with the nonce `true` and the tag `t₁ + t₀`. -/
noncomputable def twoNonceForger : MACForger (ZMod 3 × Bool) (ZMod 3) Unit where
  coins := uniformOfFintype Unit
  forge _ := .liftBind (0, false) fun t₀ => .liftBind (2, true) fun t₁ =>
    .pure ((1, true), t₁ + t₀)

/-- The deterministic win of a forger run against the tag function `G k`. -/
private def tpwin {K M N T : Type*} [DecidableEq M] [DecidableEq N] [DecidableEq T]
    (G : K → M × N → T) (k : K) (c : OracleComp (M × N) T ((M × N) × T)) : Bool :=
  decide ((c.run (G k)).2 = G k (c.run (G k)).1) &&
    decide (c.run (G k) ∉ (c.queries (G k)).map fun x => (x, G k x))

/-- The strong forgery experiment of a deterministic MAC on message-nonce pairs. -/
private theorem tp_game_eq {K M N T S : Type*} [Fintype K] [Nonempty K] [DecidableEq M]
    [DecidableEq N] [DecidableEq T] (G : K → M × N → T) (A : MACForger (M × N) T S) :
    macStrongGame (Migration.prfMac G) A =
      (uniformOfFintype K).bind fun k => A.coins.bind fun s =>
        PMF.pure (tpwin G k (A.forge s)) := by
  simp only [macStrongGame, Migration.prfMac, EncryptThenMac.detMac_gen,
    EncryptThenMac.detMac_tag, EncryptThenMac.detMac_verify, OracleComp.evalLog_pure_comp,
    PMF.pure_map, tpwin]

/-- The forgery probability for point-mass coins: the fraction of winning keys. -/
private theorem tp_winProb_game_pure {K M N T S : Type*} [Fintype K] [Nonempty K] [DecidableEq M]
    [DecidableEq N] [DecidableEq T] (G : K → M × N → T) (A : MACForger (M × N) T S) (s : S)
    (hA : A.coins = PMF.pure s) :
    winProb (macStrongGame (Migration.prfMac G) A) =
      ((Finset.univ.filter fun k => tpwin G k (A.forge s) = true).card : ℝ) /
        Fintype.card K := by
  rw [tp_game_eq, hA]
  simp only [PMF.pure_bind]
  rw [← winProb_map_uniform]
  rfl

/-- The forgery probability for uniform coins in `Unit`: the fraction of winning keys. -/
private theorem tp_winProb_game_unit {K M N T : Type*} [Fintype K] [Nonempty K] [DecidableEq M]
    [DecidableEq N] [DecidableEq T] (G : K → M × N → T) (A : MACForger (M × N) T Unit)
    (hA : A.coins = uniformOfFintype Unit) :
    winProb (macStrongGame (Migration.prfMac G) A) =
      ((Finset.univ.filter fun k => tpwin G k (A.forge ()) = true).card : ℝ) /
        Fintype.card K :=
  tp_winProb_game_pure G A () (hA.trans (Cslib.Probability.PMF.uniformOfFintype_unique Unit))

/-- The difference experiment of a point-mass adversary: the fraction of winning keys. -/
private theorem tp_winProb_differenceGame_pure {K M T : Type*} [Fintype K] [Nonempty K]
    [AddCommGroup T] [DecidableEq T] (H : K → M → T) (p : {p : M × M // p.1 ≠ p.2}) (δ : T) :
    winProb (differenceGame H (PMF.pure (p, δ))) =
      ((Finset.univ.filter fun k => H k p.1.1 - H k p.1.2 = δ).card : ℝ) / Fintype.card K := by
  have h := Cslib.Crypto.UniversalHashing.winProb_differenceGame_map H (PMF.pure ())
    (fun _ => (p, δ))
  simp only [PMF.pure_map, tsum_fintype, Fintype.sum_unique, PMF.pure_apply_self,
    ENNReal.toReal_one, one_mul] at h
  rw [h, Finset.filter_congr_decidable]

/-- The linear hash over `ZMod 3` is a `1 / 3`-DUF. -/
private theorem tp_isDifferenceUnpredictable_linHash3 :
    IsDifferenceUnpredictable linHash3 (1 / 3) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := Tests.mul_isDifferenceUnpredictable (F := ZMod 3)
  rw [ZMod.card 3] at h
  exact h

/-- The sneaky forger always wins against `linHash3` with the identically zero keyed function. -/
private theorem tp_winProb_macStrongGame_zeroF_sneakyForger :
    winProb (macStrongGame (nonceCarterWegman linHash3 PRFTests.zeroF) sneakyForger) = 1 := by
  unfold nonceCarterWegman
  rw [tp_winProb_game_unit _ _ rfl]
  rw [show (Finset.univ.filter fun k : ZMod 3 × Unit =>
      tpwin (fun k x => linHash3 k.1 x.1 + PRFTests.zeroF k.2 x.2) k (sneakyForger.forge ()) =
        true) = Finset.univ by decide]
  simp

/-- The sneaky forger wins with probability `7 / 9` against a truly random function. -/
private theorem tp_winProb_macStrongGame_randomFunction_sneakyForger :
    winProb (macStrongGame (nonceCarterWegman linHash3 fun f : Bool → ZMod 3 => f)
      sneakyForger) = 7 / 9 := by
  unfold nonceCarterWegman
  rw [tp_winProb_game_unit _ _ rfl]
  rw [show (Finset.univ.filter fun k : ZMod 3 × (Bool → ZMod 3) =>
      tpwin (fun k x => linHash3 k.1 x.1 + k.2 x.2) k (sneakyForger.forge ()) = true).card =
        21 by decide]
  simp [Fintype.card_prod, ZMod.card]
  norm_num

/-- **The tag** of the message `3` with the nonce `true` under the key `(2, ())` is
`2 · 3 + 1 = 2` in `ZMod 5`. -/
theorem nonceCarterWegman_tag_bitF :
    (nonceCarterWegman SecurityTests.linHash bitF).tag (2, ()) (3, true) = PMF.pure 2 := by
  simp only [nonceCarterWegman, Migration.prfMac, EncryptThenMac.detMac_tag]
  congr 1

/-- **Verification recomputes the tag with the given nonce**: the tag `2` verifies for the
message `3` with the nonce `true`, and not with the nonce `false`. -/
theorem nonceCarterWegman_verify_bitF :
    (nonceCarterWegman SecurityTests.linHash bitF).verify (2, ()) (3, true) 2 = true ∧
      (nonceCarterWegman SecurityTests.linHash bitF).verify (2, ()) (3, false) 2 = false := by
  simp only [nonceCarterWegman, Migration.prfMac, EncryptThenMac.detMac_verify]
  decide

/-- **Correctness**: honest tags of the nonce-based Carter–Wegman MAC verify. -/
theorem nonceCarterWegman_correct_bitF :
    (nonceCarterWegman SecurityTests.linHash bitF).Correct := by
  exact Migration.prfMac_correct _

/-- Remark 7.5's forger with a nonce asks one query, so it respects nonces. -/
theorem nonceRespecting_shiftNonceForger : shiftNonceForger.NonceRespecting := by
  intro s O
  simp only [shiftNonceForger, OracleComp.queries, List.map_cons, List.map_nil]
  decide

/-- A forger without queries respects nonces. -/
theorem nonceRespecting_silentNonceForger : silentNonceForger.NonceRespecting := by
  intro s O
  simp only [silentNonceForger, OracleComp.queries, List.map_nil]
  decide

/-- The biased forger asks at most one query on each branch, so it respects nonces. -/
theorem nonceRespecting_biasedNonceForger : biasedNonceForger.NonceRespecting := by
  intro s O
  cases s <;> simp only [biasedNonceForger, biasedForge, Bool.false_eq_true, ↓reduceIte,
    OracleComp.queries, List.map_cons, List.map_nil] <;> decide

/-- **Exercise 7.13's forger does not respect nonces**: it asks two queries with the nonce
`false`. -/
theorem not_nonceRespecting_replayForger : ¬ replayForger.NonceRespecting := by
  intro h
  have h1 := h () fun _ => 0
  simp only [replayForger, OracleComp.queries, List.map_cons, List.map_nil] at h1
  exact absurd h1 (by decide)

/-- The sneaky forger repeats the nonce `false` when the first tag is not `0`, so it does not
respect nonces. -/
theorem not_nonceRespecting_sneakyForger : ¬ sneakyForger.NonceRespecting := by
  intro h
  have h1 := h () fun _ => 1
  have h10 : ((1 : ZMod 3) = 0) = False := by decide
  simp only [sneakyForger, OracleComp.queries, h10, ↓reduceIte, List.map_cons,
    List.map_nil] at h1
  exact absurd h1 (by decide)

/-- **On every run of one scheme the sneaky forger repeats no nonce**: against `linHash3` with
the identically zero keyed function, for every key, the nonces of its queries are distinct. -/
theorem nodup_nonces_sneakyForger_zeroF (k : ZMod 3 × Unit) :
    (((sneakyForger.forge ()).queries fun x => linHash3 k.1 x.1 + PRFTests.zeroF k.2 x.2).map
      Prod.snd).Nodup := by
  simp only [sneakyForger, OracleComp.queries, linHash3, PRFTests.zeroF, mul_zero, add_zero,
    ↓reduceIte, List.map_cons, List.map_nil]
  decide

/-- **`B_F` accepts Exercise 7.13's forgery** for every hash key and every oracle `O`. -/
theorem run_noncePrfReduction_replayForger (k : ZMod 5) (O : Bool → ZMod 5) :
    (noncePrfReduction SecurityTests.linHash replayForger.forge (k, ())).run O = true := by
  simp only [noncePrfReduction, replayForger, nonceMacReduction, OracleComp.run,
    SecurityTests.linHash]
  apply decide_eq_true
  constructor
  · ring
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, not_or]
    refine ⟨fun h => absurd h.1.1 (by decide), fun h => absurd h.1.2 (by decide),
      fun h => absurd h.1.1 (by decide)⟩

/-- **`B_F` rejects a resubmitted tagged pair** for every hash key and every oracle `O`. -/
theorem run_noncePrfReduction_resubmitForger (k : ZMod 5) (O : Bool → ZMod 5) :
    (noncePrfReduction SecurityTests.linHash resubmitForger.forge (k, ())).run O = false := by
  simp only [noncePrfReduction, resubmitForger, nonceMacReduction, OracleComp.run]
  simp

/-- **Game 0 through `B_F`'s real world**: Exercise 7.13's forger wins against the MAC built from
the linear hash and `bitF` with probability `1`. -/
theorem winProb_macStrongGame_bitF_replayForger :
    winProb (macStrongGame (nonceCarterWegman SecurityTests.linHash bitF) replayForger) = 1 := by
  rw [macStrongGame_nonceCarterWegman_eq_prfReal _ _ _ rfl, Cslib.Crypto.PRF.prfReal]
  have hconst : (fun ω : Unit × (ZMod 5 × Unit) =>
      (noncePrfReduction SecurityTests.linHash replayForger.forge ω.2).run (bitF ω.1)) =
      fun _ => true := by
    funext ω
    exact run_noncePrfReduction_replayForger ω.2.1 (bitF ω.1)
  rw [hconst]
  change winProb (PMF.map (Function.const _ true) _) = 1
  rw [PMF.map_const]
  simp [winProb]

/-- **`B_H` built from Remark 7.5's forger** always outputs the triple `(0, 1, -1)`: the answered
query at the forged nonce, its message first, and its tag minus the forged tag. -/
theorem nonceDufReduction_shiftNonceForger :
    nonceDufReduction shiftNonceForger DUFReductionTests.d3 =
      PMF.pure (⟨(0, 1), by decide⟩, -1) := by
  have hout : ∀ t : ZMod 3,
      dufTriple DUFReductionTests.d3 ((1 : ZMod 3), (false, t + 1)) [((0 : ZMod 3), (false, t))] =
        (⟨(0, 1), by decide⟩, -1) := by
    decide
  simp only [nonceDufReduction, shiftNonceForger, OracleComp.evalLog_liftBind,
    OracleComp.evalLog_pure, PMF.pure_map, PMF.map_bind, List.map_cons, List.map_nil, hout,
    PMF.bind_const]

/-- **`B_H` built from a forger without queries** outputs its default triple. -/
theorem nonceDufReduction_silentNonceForger :
    nonceDufReduction silentNonceForger DUFReductionTests.d3 =
      PMF.pure DUFReductionTests.d3 := by
  simp only [nonceDufReduction, silentNonceForger, OracleComp.evalLog_pure, PMF.pure_map,
    PMF.bind_const, List.map_nil]
  rfl

/-- **`B_H` on two queries** answers with fresh uniform tags `t₀, t₁`, finds the query `(2, true)`
with the forged nonce and outputs the triple `(2, 1, t₁ - (t₁ + t₀)) = (2, 1, -t₀)`, whose
difference is uniform. -/
theorem nonceDufReduction_twoNonceForger :
    nonceDufReduction twoNonceForger DUFReductionTests.d3 =
      (uniformOfFintype (ZMod 3)).map fun t => (⟨(2, 1), by decide⟩, -t) := by
  have hout : ∀ t₀ t₁ : ZMod 3,
      dufTriple DUFReductionTests.d3 ((1 : ZMod 3), (true, t₁ + t₀))
          [((0 : ZMod 3), (false, t₀)), (2, (true, t₁))] =
        (⟨(2, 1), by decide⟩, -t₀) := by
    decide
  simp only [nonceDufReduction, twoNonceForger, OracleComp.evalLog_liftBind,
    OracleComp.evalLog_pure, PMF.pure_map, PMF.map_bind, List.map_cons, List.map_nil, hout,
    PMF.bind_const]
  rw [← PMF.bind_pure_comp]
  rfl

/-- **`B_H` turns Remark 7.5's forgery into a difference.** Against `k + m` over `ZMod 3` it wins
with probability `1`, since `H(k, 0) - H(k, 1) = -1` for every key. -/
theorem winProb_differenceGame_nonceDufReduction_shiftNonceForger :
    winProb (differenceGame PRFTests.shiftHash
      (nonceDufReduction shiftNonceForger DUFReductionTests.d3)) = 1 := by
  rw [nonceDufReduction_shiftNonceForger, tp_winProb_differenceGame_pure]
  rw [show (Finset.univ.filter fun k : ZMod 3 =>
      PRFTests.shiftHash k 0 - PRFTests.shiftHash k 1 = -1) = Finset.univ by decide]
  simp

/-- **Remark 7.5 with a nonce.** Against `k + m` over `ZMod 3` and a truly random function on the
nonces, Remark 7.5's forger wins with probability `1`. -/
theorem winProb_macStrongGame_randomFunction_shiftNonceForger :
    winProb (macStrongGame (nonceCarterWegman PRFTests.shiftHash fun f : Bool → ZMod 3 => f)
      shiftNonceForger) = 1 := by
  unfold nonceCarterWegman
  rw [tp_winProb_game_unit _ _ rfl]
  rw [show (Finset.univ.filter fun k : ZMod 3 × (Bool → ZMod 3) =>
      tpwin (fun k x => PRFTests.shiftHash k.1 x.1 + k.2 x.2) k (shiftNonceForger.forge ()) =
        true) = Finset.univ by decide]
  simp

/-- **The difference term is needed**: Remark 7.5's forger exceeds the bound `ε + 1 / |T|` with
`ε = 0`. -/
theorem not_winProb_macStrongGame_randomFunction_shiftNonceForger_le :
    ¬ winProb (macStrongGame (nonceCarterWegman PRFTests.shiftHash fun f : Bool → ZMod 3 => f)
      shiftNonceForger) ≤ 0 + 1 / 3 := by
  rw [winProb_macStrongGame_randomFunction_shiftNonceForger]
  norm_num

/-- `B_H` built from a forger without queries never wins against `k + m` over `ZMod 3`: its
default triple `(0, 1, 0)` asks for the difference `0`, and `H(k, 0) - H(k, 1) = -1`. -/
theorem winProb_differenceGame_nonceDufReduction_silentNonceForger :
    winProb (differenceGame PRFTests.shiftHash
      (nonceDufReduction silentNonceForger DUFReductionTests.d3)) = 0 := by
  rw [nonceDufReduction_silentNonceForger]
  change winProb (differenceGame PRFTests.shiftHash (PMF.pure (⟨(0, 1), by decide⟩, 0))) = 0
  rw [tp_winProb_differenceGame_pure]
  rw [show (Finset.univ.filter fun k : ZMod 3 =>
      PRFTests.shiftHash k 0 - PRFTests.shiftHash k 1 = 0) = ∅ by decide]
  simp

/-- **The pad term is attained**: against `k + m` over `ZMod 3` and a truly random function on the
nonces, a forger without queries wins with probability exactly `1 / 3`. -/
theorem winProb_macStrongGame_randomFunction_silentNonceForger :
    winProb (macStrongGame (nonceCarterWegman PRFTests.shiftHash fun f : Bool → ZMod 3 => f)
      silentNonceForger) = 1 / 3 := by
  unfold nonceCarterWegman
  rw [tp_winProb_game_unit _ _ rfl]
  rw [show (Finset.univ.filter fun k : ZMod 3 × (Bool → ZMod 3) =>
      tpwin (fun k x => PRFTests.shiftHash k.1 x.1 + k.2 x.2) k (silentNonceForger.forge ()) =
        true).card = 9 by decide]
  simp [Fintype.card_prod, ZMod.card]
  norm_num

/-- **The random-function bound for a hash that is not a `1 / 2`-DUF.** For a forger without
queries, the bound `DUFadv[B_H, H] + 1 / |T|` gives `1 / 3` against `k + m` over `ZMod 3`, which is
not a `1 / 2`-DUF. -/
theorem winProb_macStrongGame_randomFunction_silentNonceForger_le :
    winProb (macStrongGame (nonceCarterWegman PRFTests.shiftHash fun f : Bool → ZMod 3 => f)
      silentNonceForger) ≤ 1 / 3 := by
  have h := winProb_macStrongGame_nonceCarterWegman_randomFunction_le_differenceGame
    PRFTests.shiftHash silentNonceForger nonceRespecting_silentNonceForger
    DUFReductionTests.d3
  rw [winProb_differenceGame_nonceDufReduction_silentNonceForger, ZMod.card] at h
  norm_num at h
  exact h

/-- **The random-function bound for an `ε`-DUF.** With the linear hash over `ZMod 5`, a
`1 / 5`-DUF, every nonce-respecting forger with nonces in `Bool` wins against a truly random
function with probability at most `2 / 5`. -/
theorem winProb_macStrongGame_randomFunction_le_of_nonceRespecting {S : Type*}
    (A : MACForger (ZMod 5 × Bool) (ZMod 5) S) (hA : A.NonceRespecting) :
    winProb (macStrongGame (nonceCarterWegman SecurityTests.linHash fun f : Bool → ZMod 5 => f)
      A) ≤ 2 / 5 := by
  have h := IsDifferenceUnpredictable.winProb_macStrongGame_nonceCarterWegman_randomFunction_le
    SecurityTests.isDifferenceUnpredictable_linHash A hA
  rw [ZMod.card] at h
  norm_num at h
  exact h

/-- **Theorem 7.10 for an `ε`-DUF.** With the linear hash over `ZMod 5`, every nonce-respecting
forger with uniform coins and nonces in `Bool` wins against the MAC built from any keyed function
`F` with probability at most its PRF adversary's advantage plus `2 / 5`. -/
theorem winProb_macStrongGame_le_of_nonceRespecting {KF S : Type*} [Fintype KF] [Nonempty KF]
    [Fintype S] [Nonempty S] (F : KF → Bool → ZMod 5) (A : MACForger (ZMod 5 × Bool) (ZMod 5) S)
    (hcoins : A.coins = uniformOfFintype S) (hA : A.NonceRespecting) :
    winProb (macStrongGame (nonceCarterWegman SecurityTests.linHash F) A) ≤
      prfAdvantage F (noncePrfReduction SecurityTests.linHash A.forge) + 2 / 5 := by
  have h := IsDifferenceUnpredictable.winProb_macStrongGame_nonceCarterWegman_le
    SecurityTests.isDifferenceUnpredictable_linHash F A hcoins hA
  rw [ZMod.card] at h
  norm_num at h
  linarith

/-- **The random-function bound with `B_H`** for the linear hash over `ZMod 5`: every
nonce-respecting forger wins with probability at most `DUFadv[B_H, H] + 1 / 5`, which is at most
`2 / 5` since every key-blind adversary wins with probability at most `1 / 5`. -/
theorem winProb_macStrongGame_randomFunction_le_differenceGame_of_nonceRespecting {S : Type*}
    (A : MACForger (ZMod 5 × Bool) (ZMod 5) S) (hA : A.NonceRespecting) :
    winProb (macStrongGame (nonceCarterWegman SecurityTests.linHash fun f : Bool → ZMod 5 => f)
        A) ≤
      winProb (differenceGame SecurityTests.linHash (nonceDufReduction A DUFReductionTests.d5)) +
        1 / 5 ∧
    winProb (differenceGame SecurityTests.linHash (nonceDufReduction A DUFReductionTests.d5)) +
        1 / 5 ≤ 2 / 5 := by
  have h := winProb_macStrongGame_nonceCarterWegman_randomFunction_le_differenceGame
    SecurityTests.linHash A hA DUFReductionTests.d5
  rw [ZMod.card] at h
  have h2 := DUFReductionTests.winProb_differenceGame_linHash_le
    (nonceDufReduction A DUFReductionTests.d5)
  refine ⟨by exact_mod_cast h, by linarith⟩

/-- **Theorem 7.10 with `B_H`** for the linear hash over `ZMod 5`: every nonce-respecting forger
with uniform coins wins against the MAC built from any keyed function `F` with probability at
most `PRFadv[B_F, F] + DUFadv[B_H, H] + 1 / 5`. -/
theorem winProb_macStrongGame_le_differenceGame_of_nonceRespecting {KF S : Type*} [Fintype KF]
    [Nonempty KF] [Fintype S] [Nonempty S] (F : KF → Bool → ZMod 5)
    (A : MACForger (ZMod 5 × Bool) (ZMod 5) S) (hcoins : A.coins = uniformOfFintype S)
    (hA : A.NonceRespecting) :
    winProb (macStrongGame (nonceCarterWegman SecurityTests.linHash F) A) ≤
      prfAdvantage F (noncePrfReduction SecurityTests.linHash A.forge) +
        winProb (differenceGame SecurityTests.linHash (nonceDufReduction A DUFReductionTests.d5)) +
          1 / 5 := by
  have h := winProb_macStrongGame_nonceCarterWegman_le_differenceGame SecurityTests.linHash F A
    hcoins hA DUFReductionTests.d5
  rw [ZMod.card] at h
  exact_mod_cast h

/-- **Exercise 7.13's forger always wins** against the linear hash over `ZMod 5` and a truly
random function on the nonces. -/
theorem winProb_macStrongGame_randomFunction_replayForger :
    winProb (macStrongGame (nonceCarterWegman SecurityTests.linHash fun f : Bool → ZMod 5 => f)
      replayForger) = 1 := by
  unfold nonceCarterWegman
  rw [tp_winProb_game_unit _ _ rfl]
  have hall : (Finset.univ.filter fun k : ZMod 5 × (Bool → ZMod 5) =>
      tpwin (fun k x => SecurityTests.linHash k.1 x.1 + k.2 x.2) k (replayForger.forge ()) =
        true) = Finset.univ := by
    refine Finset.filter_true_of_mem fun k _ => ?_
    simp only [tpwin, replayForger, OracleComp.run, OracleComp.queries, SecurityTests.linHash,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by ring, ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false, not_or]
    refine ⟨fun h => absurd h.1.1 (by decide), fun h => absurd h.1.2 (by decide),
      fun h => absurd h.1.1 (by decide)⟩
  rw [hall, Finset.card_univ]
  have : (Fintype.card (ZMod 5 × (Bool → ZMod 5)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- **The nonce restriction is needed in the random-function bound**: Exercise 7.13's forger
exceeds `DUFadv[B_H, H] + 1 / 5` for the linear hash over `ZMod 5`, as `B_H` wins with probability
at most `1 / 5`. -/
theorem not_winProb_macStrongGame_randomFunction_replayForger_le_differenceGame :
    ¬ winProb (macStrongGame (nonceCarterWegman SecurityTests.linHash fun f : Bool → ZMod 5 => f)
        replayForger) ≤
      winProb (differenceGame SecurityTests.linHash
        (nonceDufReduction replayForger DUFReductionTests.d5)) + 1 / 5 := by
  rw [winProb_macStrongGame_randomFunction_replayForger]
  have h := DUFReductionTests.winProb_differenceGame_linHash_le
    (nonceDufReduction replayForger DUFReductionTests.d5)
  intro h'
  linarith

/-- **The nonce restriction is needed in Theorem 7.10 for an `ε`-DUF**: with a truly random
function as the keyed function the PRF term vanishes, and Exercise 7.13's forger exceeds
`PRFadv[B_F, F] + 1 / 5 + 1 / 5`. -/
theorem not_winProb_macStrongGame_replayForger_le :
    ¬ winProb (macStrongGame (nonceCarterWegman SecurityTests.linHash fun f : Bool → ZMod 5 => f)
        replayForger) ≤
      prfAdvantage (fun f : Bool → ZMod 5 => f)
        (noncePrfReduction SecurityTests.linHash replayForger.forge) + 1 / 5 + 1 / 5 := by
  rw [winProb_macStrongGame_randomFunction_replayForger,
    SecurityTests.prfAdvantage_randomFunction]
  norm_num

/-- **The biased forger always wins** against the linear hash with the identically zero keyed
function: its point-mass coins select the forgery `(2, true)` with the tag `2 t`. -/
theorem winProb_macStrongGame_zeroF_biasedNonceForger :
    winProb (macStrongGame (nonceCarterWegman SecurityTests.linHash SecurityTests.zeroF)
      biasedNonceForger) = 1 := by
  unfold nonceCarterWegman
  rw [tp_winProb_game_pure _ _ true rfl]
  rw [show (Finset.univ.filter fun k : ZMod 5 × Unit =>
      tpwin (fun k x => SecurityTests.linHash k.1 x.1 + SecurityTests.zeroF k.2 x.2) k
        (biasedNonceForger.forge true) = true) = Finset.univ by decide]
  simp

/-- **`B_F` draws uniform coins**: built from `biasedForge`, its real world accepts with
probability `1 / 2` and its random world with probability `1 / 5`, so its PRF advantage against
the identically zero keyed function is `3 / 10`. -/
theorem prfAdvantage_zeroF_noncePrfReduction_biasedForge :
    prfAdvantage SecurityTests.zeroF (noncePrfReduction SecurityTests.linHash biasedForge) =
      3 / 10 := by
  rw [prfAdvantage, Cslib.Crypto.PRF.prfReal, Cslib.Crypto.PRF.prfRand]
  have h1 := winProb_map_uniform (Ω := Unit × (ZMod 5 × Bool))
    fun ω => (noncePrfReduction SecurityTests.linHash biasedForge ω.2).run
      (SecurityTests.zeroF ω.1)
  have h2 := winProb_map_uniform (Ω := (Bool → ZMod 5) × (ZMod 5 × Bool))
    fun ω => (noncePrfReduction SecurityTests.linHash biasedForge ω.2).run ω.1
  simp only [winProb] at h1 h2
  rw [h1, h2]
  rw [show (Finset.univ.filter fun ω : Unit × (ZMod 5 × Bool) =>
      (noncePrfReduction SecurityTests.linHash biasedForge ω.2).run (SecurityTests.zeroF ω.1) =
        true).card = 5 by decide]
  rw [show (Finset.univ.filter fun ω : (Bool → ZMod 5) × (ZMod 5 × Bool) =>
      (noncePrfReduction SecurityTests.linHash biasedForge ω.2).run ω.1 = true).card = 50 by
    set_option maxRecDepth 100000 in decide]
  simp [Fintype.card_prod, ZMod.card]
  norm_num [abs_of_pos]

/-- **The uniform-coin hypothesis of Theorem 7.10 is needed**: the biased forger, which respects
nonces, wins with probability `1`, above `3 / 10 + DUFadv[B_H, H] + 1 / 5` with
`DUFadv[B_H, H] ≤ 1 / 5`. -/
theorem not_winProb_macStrongGame_zeroF_biasedNonceForger_le_differenceGame :
    ¬ winProb (macStrongGame (nonceCarterWegman SecurityTests.linHash SecurityTests.zeroF)
        biasedNonceForger) ≤
      prfAdvantage SecurityTests.zeroF
          (noncePrfReduction SecurityTests.linHash biasedNonceForger.forge) +
        winProb (differenceGame SecurityTests.linHash
          (nonceDufReduction biasedNonceForger DUFReductionTests.d5)) + 1 / 5 := by
  rw [winProb_macStrongGame_zeroF_biasedNonceForger]
  change ¬ 1 ≤ prfAdvantage SecurityTests.zeroF
      (noncePrfReduction SecurityTests.linHash biasedForge) + _ + 1 / 5
  rw [prfAdvantage_zeroF_noncePrfReduction_biasedForge]
  have h := DUFReductionTests.winProb_differenceGame_linHash_le
    (nonceDufReduction biasedNonceForger DUFReductionTests.d5)
  intro h'
  linarith

/-- **Respecting nonces on the scheme's runs is not enough.** Against `linHash3` with the
identically zero keyed function, the sneaky forger, which repeats no nonce on any run of that
scheme, wins with probability `1`; against a truly random function it wins with probability
`7 / 9`, so `PRFadv[B_F, F] = 2 / 9`, and `B_H` wins with probability at most `1 / 3`. The bound
`2 / 9 + 1 / 3 + 1 / 3 = 8 / 9` of Theorem 7.10 fails. -/
theorem not_winProb_macStrongGame_zeroF_sneakyForger_le_differenceGame :
    ¬ winProb (macStrongGame (nonceCarterWegman linHash3 PRFTests.zeroF) sneakyForger) ≤
      prfAdvantage PRFTests.zeroF (noncePrfReduction linHash3 sneakyForger.forge) +
        winProb (differenceGame linHash3 (nonceDufReduction sneakyForger DUFReductionTests.d3)) +
          1 / 3 := by
  have hstep := advantage_macStrongGame_nonceCarterWegman_eq_prfAdvantage linHash3
    PRFTests.zeroF sneakyForger rfl
  rw [advantage, tp_winProb_macStrongGame_zeroF_sneakyForger,
    tp_winProb_macStrongGame_randomFunction_sneakyForger] at hstep
  have hduf := ((isDifferenceUnpredictable_iff_forall_winProb_differenceGame_le linHash3
    (1 / 3)).mp tp_isDifferenceUnpredictable_linHash3).2
      (nonceDufReduction sneakyForger DUFReductionTests.d3)
  rw [tp_winProb_macStrongGame_zeroF_sneakyForger, ← hstep]
  norm_num at hduf ⊢
  linarith

end Cslib.Crypto.CarterWegman.NonceTests
