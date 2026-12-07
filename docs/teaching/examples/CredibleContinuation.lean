/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GameTheory.FiniteRepeatedPrisonersDilemma
import MathlibExt.GameTheory.GrimTriggerEquilibrium
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# One payoff table, two horizons

Run `lake env lean docs/teaching/examples/CredibleContinuation.lean` from the repository root.
Both repetitions use `symmetricGame Payoffs.classic.stage`; the players are `0` and `1`,
and the actions are cooperation (`true`) and defection (`false`).
-/

namespace CredibleContinuation

open MathlibExt.GameTheory
open EvolutionaryGame (symmetricGame)
open RepeatedPrisonersDilemma (Payoffs)
open GrimTriggerEquilibrium (grim)

local notation "classicGame" => symmetricGame Payoffs.classic.stage

/-- An equilibrium exists at each known finite horizon. In every such equilibrium both players
must defect after every nonterminal history, including histories that play never reaches. -/
example (N : ℕ) :
    (∃ σ, FiniteRepetition.IsSubgamePerfect classicGame N σ) ∧
    ∀ σ, FiniteRepetition.IsSubgamePerfect classicGame N σ →
      ∀ h : FiniteRepetition.History (fun _ : Fin 2 => Bool), h.length < N → ∀ i, σ i h = false :=
  ⟨Payoffs.classic_exists_isSubgamePerfect N,
    fun σ hs => (Payoffs.classic_isSubgamePerfect_iff N σ).1 hs⟩

/-- In the infinite perfectly monitored game, the weak inequality includes indifference. -/
example {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    DiscountedRepeatedGame.IsSubgamePerfect classicGame δ grim ↔ 1 / 2 ≤ δ :=
  GrimTriggerEquilibrium.grim_isSubgamePerfect_iff_half_le h0 h1

example : DiscountedRepeatedGame.IsSubgamePerfect classicGame (1 / 2) grim :=
  (GrimTriggerEquilibrium.grim_isSubgamePerfect_iff_half_le (by norm_num) (by norm_num)).2 le_rfl

example : ¬ DiscountedRepeatedGame.IsSubgamePerfect classicGame (1 / 4) grim := by
  rw [GrimTriggerEquilibrium.grim_isSubgamePerfect_iff_half_le (by norm_num) (by norm_num)]
  norm_num

example : ¬ DiscountedRepeatedGame.IsSubgamePerfect classicGame 0 grim := by
  rw [GrimTriggerEquilibrium.grim_isSubgamePerfect_iff_half_le (by norm_num) (by norm_num)]
  norm_num

example : DiscountedRepeatedGame.IsSubgamePerfect classicGame (3 / 4) grim := by
  apply (GrimTriggerEquilibrium.grim_isSubgamePerfect_iff_half_le (by norm_num) (by norm_num)).2
  norm_num

/-- Changing only the temptation payoff from five to six raises the threshold to three fifths. -/
private def higherTemptation : Payoffs := { Payoffs.classic with temptation := 6 }

example {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    DiscountedRepeatedGame.IsSubgamePerfect (symmetricGame higherTemptation.stage) δ grim ↔
      3 / 5 ≤ δ := by
  rw [GrimTriggerEquilibrium.grim_isSubgamePerfect_iff higherTemptation
    (by norm_num [higherTemptation, Payoffs.classic]) h0 h1]
  change (6 : ℝ) - 3 ≤ δ * (6 - 1) ↔ 3 / 5 ≤ δ
  constructor <;> intro h <;> linarith

/-- Newest first: both players cooperated most recently; player `0` defected the previous date. -/
private def damaged : DiscountedRepeatedGame.History (fun _ : Fin 2 => Bool) :=
  [fun _ => true, fun i => decide (i = 1)]

example (i : Fin 2) : grim damaged i = false := rfl

example (i : Fin 2) : DiscountedRepeatedGame.value classicGame (3 / 4) grim damaged i = 1 := by
  rw [GrimTriggerEquilibrium.value_grim _ (by norm_num) (by norm_num)]
  rfl

/-- At the last finite date, both players must defect even after unbroken cooperation. At the
same history, the infinite grim profile prescribes cooperation. -/
example (N : ℕ) (σ : FiniteRepetition.Profile (fun _ : Fin 2 => Bool))
    (hs : FiniteRepetition.IsSubgamePerfect classicGame (N + 1) σ) (i : Fin 2) :
    σ i (List.replicate N (fun _ => true)) = false ∧
      grim (List.replicate N (fun _ => true)) i = true := by
  constructor
  · apply Payoffs.classic_defects_of_isSubgamePerfect hs
    simp
  · apply (GrimTriggerEquilibrium.grim_apply_eq_true_iff _ _).2
    intro b hb
    rw [List.eq_of_mem_replicate hb]
    exact ⟨rfl, rfl⟩

end CredibleContinuation
