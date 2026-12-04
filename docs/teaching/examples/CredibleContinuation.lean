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
The two imports share the same stage game. No local equilibrium or payoff oracle is defined.
-/

namespace CredibleContinuation

open MathlibExt.GameTheory
open RepeatedPrisonersDilemma (Payoffs)
open GrimTriggerEquilibrium (grim)

/-- There is an equilibrium at each known finite horizon. On every nonterminal history
of every such equilibrium both players defect. No positive-period assertion is made at zero. -/
example (N : ℕ) :
    (∃ σ, FiniteRepetition.IsSubgamePerfect Payoffs.classic.stageGame N σ) ∧
    ∀ σ, FiniteRepetition.IsSubgamePerfect Payoffs.classic.stageGame N σ →
      ∀ h : FiniteRepetition.History (fun _ : Bool => Bool), h.length < N → ∀ i, σ i h = false :=
  ⟨Payoffs.classic_exists_isSubgamePerfect N,
    fun σ hs => (Payoffs.classic_isSubgamePerfect_iff N σ).1 hs⟩

/-- In the infinite perfectly monitored game, the weak inequality includes indifference. -/
example {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    DiscountedRepeatedGame.IsSubgamePerfect Payoffs.classic.stageGame δ grim ↔ 1 / 2 ≤ δ :=
  GrimTriggerEquilibrium.grim_isSubgamePerfect_iff_half_le h0 h1

example : DiscountedRepeatedGame.IsSubgamePerfect Payoffs.classic.stageGame (1 / 2) grim :=
  (GrimTriggerEquilibrium.grim_isSubgamePerfect_iff_half_le (by norm_num) (by norm_num)).2 le_rfl

example : ¬ DiscountedRepeatedGame.IsSubgamePerfect Payoffs.classic.stageGame (1 / 4) grim := by
  rw [GrimTriggerEquilibrium.grim_isSubgamePerfect_iff_half_le (by norm_num) (by norm_num)]
  norm_num

example : ¬ DiscountedRepeatedGame.IsSubgamePerfect Payoffs.classic.stageGame 0 grim := by
  rw [GrimTriggerEquilibrium.grim_isSubgamePerfect_iff_half_le (by norm_num) (by norm_num)]
  norm_num

example : DiscountedRepeatedGame.IsSubgamePerfect Payoffs.classic.stageGame (3 / 4) grim := by
  apply (GrimTriggerEquilibrium.grim_isSubgamePerfect_iff_half_le (by norm_num) (by norm_num)).2
  norm_num

/-- Changing only the temptation payoff from five to six raises the threshold to three fifths. -/
private def higherTemptation : Payoffs := { Payoffs.classic with temptation := 6 }

example {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    DiscountedRepeatedGame.IsSubgamePerfect higherTemptation.stageGame δ grim ↔ 3 / 5 ≤ δ := by
  rw [GrimTriggerEquilibrium.grim_isSubgamePerfect_iff higherTemptation
    (by norm_num [higherTemptation, Payoffs.classic]) h0 h1]
  change (6 : ℝ) - 3 ≤ δ * (6 - 1) ↔ 3 / 5 ≤ δ
  constructor <;> intro h <;> linarith

/-- Newest first: both players cooperated most recently, but one defected the previous date. -/
private def damaged : DiscountedRepeatedGame.History (fun _ : Bool => Bool) := [fun _ => true, id]

example (i : Bool) : grim damaged i = false := rfl

example (i : Bool) : DiscountedRepeatedGame.value Payoffs.classic.stageGame (3 / 4) grim
    damaged i = 1 := by
  rw [GrimTriggerEquilibrium.value_grim _ (by norm_num) (by norm_num)]
  rfl

/-- At the last date, finite and infinite play give opposite prescriptions even after a clean
history: the former must defect while the sufficiently patient grim profile cooperates. -/
example (N : ℕ) (σ : FiniteRepetition.Profile (fun _ : Bool => Bool))
    (hs : FiniteRepetition.IsSubgamePerfect Payoffs.classic.stageGame (N + 1) σ) (i : Bool) :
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
