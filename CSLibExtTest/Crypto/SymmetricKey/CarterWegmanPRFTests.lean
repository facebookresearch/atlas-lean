/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.CarterWegmanPRF
public import Mathlib.Data.ZMod.Defs

/-!
# Tests for the PRF step of Carter–Wegman security

* **Transcripts and tapes.** Recording the transcript of one query gives the query and its
  answer, asks no extra query, and eager sampling with transcripts runs a one-query computation
  on a one-entry tape.
* **The MAC and `B_F`.** The Carter–Wegman MAC is correct, and the PRF adversary built from a
  one-query forger makes at most two queries.
* **Remark 7.5.** With the polynomial hash on one-block messages, `H(k, (m)) = k + m`, which is
  not difference unpredictable, the forger that asks for the tag `(r, v)` of `0` and outputs
  `(1, (r, v + 1))` wins the strong forgery experiment with probability `1` for every keyed
  function. The real world of its PRF adversary then wins with probability `1` as well, and the
  PRF adversary has advantage `0`: the forgery owes nothing to the keyed function.
* **The PRF step is not vacuous.** Against the identically zero keyed function, the forger that
  resubmits the tag value of `0` with the other randomizer, a strong forgery on a queried
  message, wins with probability `1`; against a truly random function it wins with probability
  `1 / 3`. So its PRF adversary has advantage `2 / 3` against the zero function.
* **The hypotheses are needed.** Eager sampling with a tape shorter than the number of queries
  returns the default. With the query budget `0`, the PRF adversary of a one-query forger always
  outputs `false`, so Game 0 is not its real world and the PRF step fails; and for a forger with
  point-mass coins the strong forgery experiment and the real world, which draws uniform coins,
  differ.
-/

@[expose] public section

namespace Cslib.Crypto.CarterWegman.PRFTests

open Cslib.Crypto.Framework Cslib.Crypto.Framework.OracleComp Cslib.Crypto.CarterWegman
open Cslib.Crypto.PRF (prfAdvantage prfReal)
open Cslib.Probability.PMF (uniformOfFintype)

/-- The polynomial hash on one-block messages over `ZMod 3`, `H(k, (m)) = k + m`. It is not
difference unpredictable: `H(k, 1) - H(k, 0) = 1` for every key (Boneh and Shoup, Section 7.4). -/
def shiftHash (k m : ZMod 3) : ZMod 3 := k + m

/-- **Remark 7.5's forger.** It asks for the tag `(r, v)` of `0` and outputs `(1, (r, v + 1))`. -/
noncomputable def shiftForger (R : Type*) : MACForger (ZMod 3) (R × ZMod 3) Unit where
  coins := uniformOfFintype Unit
  forge _ := .liftBind 0 fun t => .pure (1, (t.1, t.2 + 1))

/-- A forger that asks for the tag `(r, v)` of `0` and outputs `(0, (!r, v))`: the same tag value
with the other randomizer. -/
noncomputable def rerandForger : MACForger (ZMod 3) (Bool × ZMod 3) Unit where
  coins := uniformOfFintype Unit
  forge _ := .liftBind 0 fun t => .pure (0, (!t.1, t.2))

/-- A forger with point-mass coins `true`. On coins `true` it runs Remark 7.5's forgery; on coins
`false` it resubmits the tag it received for `0`, which is never a strong forgery. -/
noncomputable def biasedForger (R : Type*) : MACForger (ZMod 3) (R × ZMod 3) Bool where
  coins := PMF.pure true
  forge b := .liftBind 0 fun t => .pure (if b then (1, (t.1, t.2 + 1)) else (0, t))

/-- The keyed function on `Bool` that is identically zero. -/
def zeroF (_ : Unit) (_ : Bool) : ZMod 3 := 0

/-- **Remark 7.5's forgery wins, per sample.** With the tag `(r, v)` of `0`, the forgery
`(1, (r, v + 1))` verifies and is fresh. -/
private theorem shiftWin {KF R : Type*} [DecidableEq R] (F : KF → R → ZMod 3)
    (k : ZMod 3 × KF) (a : R) :
    (decide (shiftHash k.1 0 + F k.2 a + 1 = shiftHash k.1 1 + F k.2 a) &&
      decide (((1 : ZMod 3), (a, shiftHash k.1 0 + F k.2 a + 1)) ∉
        [((0 : ZMod 3), (a, shiftHash k.1 0 + F k.2 a))])) = true := by
  have hve : shiftHash k.1 0 + F k.2 a + 1 = shiftHash k.1 1 + F k.2 a := by
    simp only [shiftHash]
    abel
  simp [hve]

/-- The strong forgery experiment for Remark 7.5's forger is constantly `true`. -/
private theorem macStrongGame_shiftForger {KF R : Type*} [Fintype KF] [Nonempty KF]
    [Fintype R] [Nonempty R] [DecidableEq R] (F : KF → R → ZMod 3) :
    macStrongGame (carterWegman shiftHash F) (shiftForger R) = PMF.pure true := by
  simp only [macStrongGame, carterWegman, shiftForger, evalLog_liftBind, evalLog_pure,
    PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def, shiftWin,
    PMF.bind_const]

/-- **Resubmitting under the other randomizer wins against `zeroF`, per sample.** The tag value
is the hash alone, so it verifies under the other randomizer, which is fresh. -/
private theorem rerandWinZero (k : ZMod 3 × Unit) (r : Bool) :
    (decide (shiftHash k.1 0 + zeroF k.2 r = shiftHash k.1 0 + zeroF k.2 (!r)) &&
      decide (((0 : ZMod 3), ((!r, shiftHash k.1 0 + zeroF k.2 r))) ∉
        [((0 : ZMod 3), (r, shiftHash k.1 0 + zeroF k.2 r))])) = true := by
  have hve : shiftHash k.1 0 + zeroF k.2 r = shiftHash k.1 0 + zeroF k.2 (!r) := by
    simp only [zeroF]
  have hfr : ((0 : ZMod 3), ((!r, shiftHash k.1 0 + zeroF k.2 r))) ∉
      [((0 : ZMod 3), (r, shiftHash k.1 0 + zeroF k.2 r))] :=
    fun h => Bool.not_ne_self _ (congrArg (fun p => p.2.1) (List.mem_singleton.mp h))
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hve, hfr⟩

/-- The strong forgery experiment for the resubmitting forger against `zeroF` is `true`. -/
private theorem macStrongGame_zeroF_rerand :
    macStrongGame (carterWegman shiftHash zeroF) rerandForger = PMF.pure true := by
  simp only [macStrongGame, carterWegman, rerandForger, evalLog_liftBind, evalLog_pure,
    PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def, rerandWinZero,
    PMF.bind_const]

/-- **Resubmitting wins against a random function iff it agrees on both randomizers.** The
forgery is always fresh; it verifies exactly when `f` agrees at the two randomizers. -/
private theorem rerandWinRand (k : ZMod 3 × (Bool → ZMod 3)) (a : Bool) :
    (decide (shiftHash k.1 0 + k.2 a = shiftHash k.1 0 + k.2 !a) &&
      decide (((0 : ZMod 3), ((!a, shiftHash k.1 0 + k.2 a))) ∉
        [((0 : ZMod 3), (a, shiftHash k.1 0 + k.2 a))])) =
      decide (k.2 true = k.2 false) := by
  have hPR : (shiftHash k.1 0 + k.2 a = shiftHash k.1 0 + k.2 !a) ↔
      (k.2 true = k.2 false) := by
    rw [add_left_cancel_iff]
    cases a
    · simp only [Bool.not_false]
      exact eq_comm
    · simp only [Bool.not_true]
  have hQ : ((0 : ZMod 3), ((!a, shiftHash k.1 0 + k.2 a))) ∉
      [((0 : ZMod 3), (a, shiftHash k.1 0 + k.2 a))] :=
    fun h => Bool.not_ne_self _ (congrArg (fun p => p.2.1) (List.mem_singleton.mp h))
  simp only [hPR, hQ, not_false_eq_true, decide_true, Bool.and_true]

/-- The strong forgery experiment for the resubmitting forger against a random function tests
whether the function agrees at the two randomizers. -/
private theorem macStrongGame_random_rerand :
    macStrongGame (carterWegman shiftHash (fun f : Bool → ZMod 3 => f)) rerandForger =
      (uniformOfFintype (ZMod 3 × (Bool → ZMod 3))).map fun k =>
        decide (k.2 true = k.2 false) := by
  simp only [macStrongGame, carterWegman, rerandForger, evalLog_liftBind, evalLog_pure,
    PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def, rerandWinRand,
    PMF.bind_const]
  rfl

/-- **The PRF adversary runs `false` on the replaying coins.** On coins `false` the biased
forger resubmits its tag, which is never a strong forgery. -/
private theorem runBiasedFalseAux {R : Type*} [DecidableEq R] (O : R → ZMod 3)
    (k₁ : ZMod 3) (Q : ℕ) (ρ : Fin (Q + 1) → R) :
    (prfReduction shiftHash (Q + 1) (biasedForger R).forge (k₁, false, ρ)).run O =
      false := by
  simp only [prfReduction, biasedForger, run_simTape, withLog, runTape,
    List.nil_append, OracleComp.run]
  simp

/-- The strong forgery experiment for the biased forger is constantly `true`: its point-mass
coins always run Remark 7.5's forgery. -/
private theorem macStrongGame_biased {KF R : Type*} [Fintype KF] [Nonempty KF]
    [Fintype R] [Nonempty R] [DecidableEq R] (F : KF → R → ZMod 3) :
    macStrongGame (carterWegman shiftHash F) (biasedForger R) = PMF.pure true := by
  have hcoins : (biasedForger R).coins = PMF.pure true := rfl
  have hforge : (biasedForger R).forge true = (shiftForger R).forge () := rfl
  simp only [macStrongGame, carterWegman, hcoins, PMF.pure_bind, hforge, shiftForger,
    evalLog_liftBind, evalLog_pure, PMF.map_bind, PMF.pure_map, PMF.bind_map,
    Function.comp_def, shiftWin, PMF.bind_const]

/-- Recording the transcript of a single query gives the answer and the transcript
`[(x, y)]`. -/
theorem evalPMF_withLog_query {X Y : Type*} (O : X → PMF Y) (x : X) :
    FreeM.evalPMF O (withLog [] (.liftBind x .pure : OracleComp X Y Y)) =
      (O x).map fun y => (y, [(x, y)]) := by
  rw [evalPMF_withLog, evalLog_liftBind]
  simp only [evalLog_pure, List.nil_append, ← PMF.bind_pure_comp,
    Function.comp_def, PMF.pure_bind, PMF.bind_bind]

/-- Remark 7.5's forger makes one tagging query. -/
theorem queryBounded_shiftForger (R : Type*) : (shiftForger R).QueryBounded 1 := by
  intro r
  exact FreeM.isQueryBounded_liftBind (q := 0) fun _ =>
    FreeM.isQueryBounded_pure 0 _

/-- Recording the transcript of Remark 7.5's forger keeps its single query. -/
theorem isQueryBounded_withLog_shiftForger (R : Type*) :
    FreeM.IsQueryBounded 1 (withLog [] ((shiftForger R).forge ())) := by
  exact isQueryBounded_withLog [] (queryBounded_shiftForger R ())

/-- **The query bound of `withLog` is needed**: recording the transcript of a computation that
asks one query does not give a computation without queries. -/
theorem not_isQueryBounded_withLog_zero :
    ¬ FreeM.IsQueryBounded 0 (withLog [] (.liftBind () .pure : OracleComp Unit Bool Bool)) := by
  intro h
  obtain ⟨x, hx, -⟩ := FreeM.eq_pure_of_isQueryBoundedWith_zero h
  simp only [withLog] at hx
  injection hx

/-- **Eager sampling with transcripts for one query.** A single query answered by `e x r` for a
fresh uniform `r` is a one-entry uniform tape. -/
theorem map_evalLog_eq_runTape_query {X Y Rnd γ : Type*} [Fintype Rnd] [Nonempty Rnd]
    (e : X → Rnd → Y) (g : Y × List (X × Y) → γ) (x : X) :
    PMF.map g (evalLog (fun x => (uniformOfFintype Rnd).map (e x))
        (.liftBind x .pure : OracleComp X Y Y)) =
      (uniformOfFintype (Fin 1 → Rnd)).map fun ρ => g (e x (ρ 0), [(x, e x (ρ 0))]) := by
  obtain ⟨r₀⟩ := ‹Nonempty Rnd›
  have hc : FreeM.IsQueryBounded 1 (.liftBind x .pure : OracleComp X Y Y) :=
    FreeM.isQueryBounded_liftBind (q := 0) fun _ => FreeM.isQueryBounded_pure 0 _
  rw [map_evalLog_eq_runTape e g (g (e x r₀, [(x, e x r₀)])) hc]
  congr 1

/-- **The query bound of eager sampling is needed.** With a tape of `0` entries, a computation
making one query runs out of randomness and returns the default `false`, while its answer under
fresh uniform randomness is a uniform bit. -/
theorem map_evalLog_ne_runTape_of_budget_zero :
    PMF.map (fun p => p.1) (evalLog (fun _ => (uniformOfFintype Bool).map id)
        (.liftBind () .pure : OracleComp Unit Bool Bool)) ≠
      (uniformOfFintype (Fin 0 → Bool)).map fun ρ =>
        runTape (fun _ r => r) false (fun a _ _ => a.1)
          (withLog [] (.liftBind () .pure : OracleComp Unit Bool Bool)) 0 ρ := by
  have hL : PMF.map (fun p => p.1) (evalLog (fun _ => (uniformOfFintype Bool).map id)
        (.liftBind () .pure : OracleComp Unit Bool Bool)) =
      (uniformOfFintype Bool).map id := by
    simp only [evalLog_liftBind, evalLog_pure, PMF.map_bind, PMF.pure_map, PMF.bind_pure]
  have hR : (uniformOfFintype (Fin 0 → Bool)).map (fun ρ =>
        runTape (fun _ r => r) false (fun a _ _ => a.1)
          (withLog [] (.liftBind () .pure : OracleComp Unit Bool Bool)) 0 ρ) =
      PMF.pure false := by
    have hr : ∀ ρ : Fin 0 → Bool, runTape (fun _ r => r) false (fun a _ _ => a.1)
        (withLog [] (.liftBind () .pure : OracleComp Unit Bool Bool)) 0 ρ = false :=
      fun ρ => by simp only [withLog, runTape]
    simp only [hr]
    exact PMF.map_const _ _
  have hU : winProb (uniformOfFintype Bool) = 1 / 2 := winProb_fairCoin
  have hRw : winProb (PMF.pure false) = 0 := by simp
  intro h
  have hw := congrArg winProb h
  rw [hL, hR, PMF.map_id, hU, hRw] at hw
  norm_num at hw

/-- The Carter–Wegman MAC with the one-block polynomial hash is correct. -/
theorem carterWegman_shiftHash_correct {KF R : Type*} [Fintype KF] [Nonempty KF] [Fintype R]
    [Nonempty R] (F : KF → R → ZMod 3) : (carterWegman shiftHash F).Correct := by
  exact carterWegman_correct shiftHash F

/-- The PRF adversary built from Remark 7.5's forger makes at most two queries. -/
theorem isQueryBounded_prfReduction_shiftForger {R : Type*} [DecidableEq R]
    (ω : ZMod 3 × Unit × (Fin 1 → R)) :
    FreeM.IsQueryBounded 2 (prfReduction shiftHash 1 (shiftForger R).forge ω) := by
  exact isQueryBounded_prfReduction shiftHash 1 _ ω

/-- **Remark 7.5.** Remark 7.5's forger wins the strong forgery experiment against the
Carter–Wegman MAC with the one-block polynomial hash with probability `1`, for every keyed
function. -/
theorem winProb_macStrongGame_shiftForger {KF R : Type*} [Fintype KF] [Nonempty KF] [Fintype R]
    [Nonempty R] [DecidableEq R] (F : KF → R → ZMod 3) :
    winProb (macStrongGame (carterWegman shiftHash F) (shiftForger R)) = 1 := by
  simp [macStrongGame_shiftForger]

/-- The real world of the PRF adversary built from Remark 7.5's forger wins with probability
`1`. -/
theorem winProb_prfReal_prfReduction_shiftForger {KF R : Type*} [Fintype KF] [Nonempty KF]
    [Fintype R] [Nonempty R] [DecidableEq R] (F : KF → R → ZMod 3) :
    winProb (prfReal F (prfReduction shiftHash 1 (shiftForger R).forge)) = 1 := by
  have hcoins : (shiftForger R).coins = uniformOfFintype Unit := rfl
  have h := macStrongGame_carterWegman_eq_prfReal shiftHash F 1 (shiftForger R) hcoins
    (queryBounded_shiftForger R)
  rw [← h]
  exact winProb_macStrongGame_shiftForger F

/-- **The DUF term is needed.** The PRF adversary built from Remark 7.5's forger has PRF
advantage `0` against every keyed function, although the forger always wins. -/
theorem prfAdvantage_prfReduction_shiftForger {KF R : Type*} [Fintype KF] [Nonempty KF]
    [Fintype R] [Nonempty R] [DecidableEq R] (F : KF → R → ZMod 3) :
    prfAdvantage F (prfReduction shiftHash 1 (shiftForger R).forge) = 0 := by
  have hcoins : (shiftForger R).coins = uniformOfFintype Unit := rfl
  have h := advantage_macStrongGame_carterWegman_eq_prfAdvantage shiftHash
    F 1 (shiftForger R) hcoins (queryBounded_shiftForger R)
  have e0 := winProb_macStrongGame_shiftForger F
  have e1 := winProb_macStrongGame_shiftForger (fun f : R → ZMod 3 => f)
  rw [← h]
  unfold advantage
  rw [e0, e1]
  norm_num

/-- Against the identically zero keyed function, resubmitting the tag value with the other
randomizer is a strong forgery with probability `1`. -/
theorem winProb_macStrongGame_zeroF_rerandForger :
    winProb (macStrongGame (carterWegman shiftHash zeroF) rerandForger) = 1 := by
  simp [macStrongGame_zeroF_rerand]

/-- Against a truly random function, resubmitting the tag value with the other randomizer wins
with probability `1 / 3`, the chance that the function agrees at the two randomizers. -/
theorem winProb_macStrongGame_randomFunction_rerandForger :
    winProb (macStrongGame (carterWegman shiftHash fun f : Bool → ZMod 3 => f) rerandForger) =
      1 / 3 := by
  rw [macStrongGame_random_rerand, winProb_map_uniform]
  have h9 : (Finset.univ.filter fun k : ZMod 3 × (Bool → ZMod 3) =>
      decide (k.2 true = k.2 false) = true).card = 9 := by decide
  have h27 : Fintype.card (ZMod 3 × (Bool → ZMod 3)) = 27 := by decide
  rw [h9, h27]
  norm_num

/-- **The PRF step is not vacuous.** The PRF adversary built from the resubmitting forger has PRF
advantage `2 / 3` against the identically zero keyed function. -/
theorem prfAdvantage_zeroF_prfReduction_rerandForger :
    prfAdvantage zeroF (prfReduction shiftHash 1 rerandForger.forge) = 2 / 3 := by
  have hcoins : rerandForger.coins = uniformOfFintype Unit := rfl
  have hA : rerandForger.QueryBounded 1 := fun _ =>
    FreeM.isQueryBounded_liftBind (q := 0) fun _ => FreeM.isQueryBounded_pure 0 _
  have h := advantage_macStrongGame_carterWegman_eq_prfAdvantage shiftHash
    zeroF 1 rerandForger hcoins hA
  rw [← h]
  unfold advantage
  rw [winProb_macStrongGame_zeroF_rerandForger,
    winProb_macStrongGame_randomFunction_rerandForger]
  norm_num

/-- **The query budget is needed in the PRF step.** With budget `0`, the PRF adversary built from
the resubmitting forger always outputs `false`, so its PRF advantage is `0`, while the strong
forgery experiments against the zero function and a truly random function differ by `2 / 3`. -/
theorem prfAdvantage_zeroF_prfReduction_rerandForger_of_budget_zero :
    prfAdvantage zeroF (prfReduction shiftHash 0 rerandForger.forge) = 0 := by
  have hD : ∀ ω : ZMod 3 × Unit × (Fin 0 → Bool),
      prfReduction shiftHash 0 rerandForger.forge ω = .pure false := fun ω => by
    simp only [prfReduction, rerandForger, withLog, simTape]
  have hReal : prfReal zeroF (prfReduction shiftHash 0 rerandForger.forge) =
      PMF.pure false := by
    simp only [prfReal, hD, OracleComp.run]
    exact PMF.map_const _ _
  have hRand : Cslib.Crypto.PRF.prfRand
      (prfReduction shiftHash 0 rerandForger.forge) = PMF.pure false := by
    simp only [Cslib.Crypto.PRF.prfRand, hD, OracleComp.run]
    exact PMF.map_const _ _
  simp [prfAdvantage, hReal, hRand]

/-- **The query budget is needed.** With budget `0`, the PRF adversary built from a one-query
forger always outputs `false`, so its real world is not the strong forgery experiment. -/
theorem macStrongGame_ne_prfReal_of_budget_zero {KF R : Type*} [Fintype KF] [Nonempty KF]
    [Fintype R] [Nonempty R] [DecidableEq R] (F : KF → R → ZMod 3) :
    macStrongGame (carterWegman shiftHash F) (shiftForger R) ≠
      prfReal F (prfReduction shiftHash 0 (shiftForger R).forge) := by
  have hD0 : ∀ ω : ZMod 3 × Unit × (Fin 0 → R),
      prfReduction shiftHash 0 (shiftForger R).forge ω = .pure false := fun ω => by
    simp only [prfReduction, shiftForger, withLog, simTape]
  have hReal0 : prfReal F (prfReduction shiftHash 0 (shiftForger R).forge) =
      PMF.pure false := by
    simp only [prfReal, hD0, OracleComp.run]
    exact PMF.map_const _ _
  have hRw0 : winProb (prfReal F (prfReduction shiftHash 0 (shiftForger R).forge)) = 0 := by
    rw [hReal0]
    simp
  intro h
  have hw := congrArg winProb h
  rw [winProb_macStrongGame_shiftForger, hRw0] at hw
  norm_num at hw

/-- **Uniform coins are needed.** For a forger whose coins are the point mass at `true`, the
strong forgery experiment wins with probability `1`, while the real world of its PRF adversary
draws uniform coins and so also runs the forger on the coins `false`, where it loses. -/
theorem macStrongGame_ne_prfReal_biasedForger {KF R : Type*} [Fintype KF] [Nonempty KF]
    [Fintype R] [Nonempty R] [DecidableEq R] (F : KF → R → ZMod 3) :
    macStrongGame (carterWegman shiftHash F) (biasedForger R) ≠
      prfReal F (prfReduction shiftHash 1 (biasedForger R).forge) := by
  have hrun0 : ∀ (O : R → ZMod 3) (k₁ : ZMod 3) (ρ : Fin 1 → R),
      (prfReduction shiftHash 1 (biasedForger R).forge (k₁, false, ρ)).run O =
        false :=
    fun O k₁ ρ => runBiasedFalseAux O k₁ 0 ρ
  have hmem : false ∈
      (prfReal F (prfReduction shiftHash 1 (biasedForger R).forge)).support := by
    simp only [prfReal, PMF.mem_support_map_iff]
    obtain ⟨k₂⟩ := ‹Nonempty KF›
    obtain ⟨r₀⟩ := ‹Nonempty R›
    refine ⟨(k₂, (0, (false, fun _ => r₀))), ?_, ?_⟩
    · simp only [uniformOfFintype,
        Cslib.Probability.PMF.mem_support_uniformOfFinset_iff, Finset.mem_univ]
    · exact hrun0 _ _ _
  intro h
  rw [← h] at hmem
  rw [macStrongGame_biased] at hmem
  simp at hmem

end Cslib.Crypto.CarterWegman.PRFTests
