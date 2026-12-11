/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SubgamePerfectEquilibrium
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-!
# Subgame perfection with chance nodes

* A fair coin between payoffs `0` and `2` gives the expected payoff `1`.
* In a two-player tree whose root chance move never draws its second child, player `0`'s
  choice there does not affect the payoffs of the whole tree. Choosing the worse action keeps a
  pure Nash equilibrium of the whole tree, but it is not subgame perfect; choosing the better
  action is subgame perfect, and every subgame-perfect equilibrium makes that choice.
* On a tree without chance nodes that has one decision node and two leaves, the choice of the
  worse action is not subgame perfect in the sense of `PerfectInfoGame.Profile.IsSubgamePerfect`
  either, which follows through `isSubgamePerfect_ofPerfectInfoGame_iff`.
* On every tree without chance nodes, a Nash equilibrium of `PerfectInfoGame.inducedGame` gives one
  of the strategic form, through `strategyEquiv`.
* On trees without chance nodes whose players are indexed by `ℕ`, subgame perfection and
  backward induction agree, through
  `PerfectInfoGame.Profile.isSubgamePerfect_iff_isBackwardInduction`.
-/

open MathlibExt.GameTheory PerfectInfoChanceGame

namespace MathlibExtTest.GameTheory.SubgamePerfectEquilibrium

/-! ### Expected payoff at a chance node -/

private noncomputable def fairCoin : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => ENNReal.ofReal (1 / 2)) (by
    rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private def coinChild : Fin 2 → PerfectInfoChanceGame Unit
  | 0 => .leaf fun _ => 0
  | 1 => .leaf fun _ => 2

private noncomputable def coinGame : PerfectInfoChanceGame Unit := .chance fairCoin coinChild

example (σ : ∀ i, Strategy coinGame i) : coinGame.outcome σ () = 1 := by
  change ∑ k, (fairCoin k).toReal * (coinChild k).outcome (fun i => σ i k) () = 1
  rw [Fin.sum_univ_two]
  change (fairCoin 0).toReal * 0 + (fairCoin 1).toReal * 2 = 1
  simp only [fairCoin, PMF.ofFintype_apply]
  rw [ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-! ### A choice after a chance move that is never drawn -/

-- Player `1` chooses between `(0, 1)` and `(0, 0)`.
private def drawnChild : Fin 2 → PerfectInfoChanceGame (Fin 2)
  | 0 => .leaf ![0, 1]
  | 1 => .leaf ![0, 0]

-- Player `0` chooses between `(0, 0)` and `(1, 0)`.
private def undrawnChild : Fin 2 → PerfectInfoChanceGame (Fin 2)
  | 0 => .leaf ![0, 0]
  | 1 => .leaf ![1, 0]

private def rootChild : Fin 2 → PerfectInfoChanceGame (Fin 2)
  | 0 => .node 1 drawnChild
  | 1 => .node 0 undrawnChild

-- The root chance move draws its first child with probability `1`.
private noncomputable def game : PerfectInfoChanceGame (Fin 2) := .chance (PMF.pure 0) rootChild

-- Player `1` chooses `b` at the drawn node and player `0` chooses `a` at the undrawn node.
private def profile (a b : Fin 2) : ∀ i, Strategy game i := fun _ k =>
  match k with
  | 0 => (fun _ => b, fun k' => match k' with | 0 => () | 1 => ())
  | 1 => (fun _ => a, fun k' => match k' with | 0 => () | 1 => ())

private theorem game_outcome (τ : ∀ i, Strategy game i) (p : Fin 2) :
    game.outcome τ p = (rootChild 0).outcome (fun i => τ i 0) p := by
  change ∑ k, ((PMF.pure 0 : PMF (Fin 2)) k).toReal * (rootChild k).outcome (fun i => τ i k) p = _
  simp [Fin.sum_univ_two, PMF.pure_apply]

private theorem drawn_outcome_zero (b : Fin 2) (τ : ∀ i, Strategy (drawnChild b) i) :
    (drawnChild b).outcome τ 0 = 0 := by
  fin_cases b <;> rfl

private theorem drawn_outcome_one_le (b : Fin 2) (τ : ∀ i, Strategy (drawnChild b) i) :
    (drawnChild b).outcome τ 1 ≤ 1 := by
  fin_cases b
  · change (1 : ℝ) ≤ 1
    norm_num
  · change (0 : ℝ) ≤ 1
    norm_num

-- Choosing the worse action at the undrawn node keeps a pure Nash equilibrium of the whole tree.
example : _root_.IsPureNash (strategicForm game).cost (profile 0 0) := by
  rw [isPureNash_strategicForm_iff]
  intro i s
  rw [game_outcome, game_outcome]
  fin_cases i
  · exact (drawn_outcome_zero _ _).trans_le (drawn_outcome_zero _ _).ge
  · exact drawn_outcome_one_le _ _

-- It is not subgame perfect: player `0` gains by switching at the undrawn node.
example : ¬ IsSubgamePerfect game (profile 0 0) := by
  intro h
  have hle := (isPureNash_strategicForm_iff _ _).1 (h (.underChance 1 .root)) 0
    (fun _ => 1, fun k => match k with | 0 => () | 1 => ())
  change (1 : ℝ) ≤ 0 at hle
  norm_num at hle

private theorem profile_one_isBackwardInduction :
    IsBackwardInduction game (profile 1 0) := by
  intro k
  fin_cases k
  · refine ⟨fun k' => ?_, fun k' => ?_⟩
    · fin_cases k'
      · change (1 : ℝ) ≤ 1
        norm_num
      · change (0 : ℝ) ≤ 1
        norm_num
    · fin_cases k' <;> trivial
  · refine ⟨fun k' => ?_, fun k' => ?_⟩
    · fin_cases k'
      · change (0 : ℝ) ≤ 1
        norm_num
      · change (1 : ℝ) ≤ 1
        norm_num
    · fin_cases k' <;> trivial

-- Choosing the better action at the undrawn node is subgame perfect.
example : IsSubgamePerfect game (profile 1 0) :=
  profile_one_isBackwardInduction.isSubgamePerfect

-- Every subgame-perfect equilibrium chooses the better action at the undrawn node.
example (σ : ∀ i, Strategy game i) (h : IsSubgamePerfect game σ) : (σ 0 1).1 rfl = 1 := by
  have hopt := ((isSubgamePerfect_iff_isBackwardInduction game σ).1 h 1).1 1
  change (1 : ℝ) ≤ (undrawnChild ((σ 0 1).1 rfl)).outcome _ 0 at hopt
  generalize (σ 0 1).1 rfl = a at hopt ⊢
  fin_cases a
  · change (1 : ℝ) ≤ 0 at hopt
    norm_num at hopt
  · rfl

example : ∃ σ, IsBackwardInduction game σ ∧ IsSubgamePerfect game σ :=
  exists_isSubgamePerfect game

/-! ### A tree without chance nodes -/

private def oneNodeChild : Fin 2 → PerfectInfoGame (Fin 2)
  | 0 => .leaf ![0, 0]
  | 1 => .leaf ![1, 0]

private def oneNode : PerfectInfoGame (Fin 2) := .node 0 oneNodeChild

-- Player `0` chooses the worse action.
private def worse : PerfectInfoGame.Profile oneNode :=
  .node 0 oneNodeChild 0 fun k => match k with
    | 0 => .leaf _
    | 1 => .leaf _

example : ¬ worse.IsSubgamePerfect := by
  rw [← toProfile_ofProfile worse, ← isSubgamePerfect_ofPerfectInfoGame_iff,
    isSubgamePerfect_iff_isBackwardInduction]
  intro h
  have hle := h.1 1
  change (1 : ℝ) ≤ 0 at hle
  norm_num at hle

-- A Nash equilibrium of the induced normal form gives one of the strategic form.
example (t : PerfectInfoGame (Fin 2)) : ∃ σ, (strategicForm (ofPerfectInfoGame t)).IsNash σ := by
  obtain ⟨ρ, hρ⟩ := PerfectInfoGame.exists_isNash_inducedGame t
  refine ⟨fun i => (strategyEquiv t i).symm (ρ i), ?_⟩
  rw [isNash_strategicForm_ofPerfectInfoGame_iff]
  simpa only [Equiv.apply_symm_apply] using hρ

-- The one-shot deviation principle on trees without chance nodes needs no finiteness of the
-- player type: here the players are indexed by `ℕ`.
example {t : PerfectInfoGame ℕ} (τ : PerfectInfoGame.Profile t) (h : τ.IsSubgamePerfect) :
    τ.IsBackwardInduction :=
  (PerfectInfoGame.Profile.isSubgamePerfect_iff_isBackwardInduction τ).1 h

example {t : PerfectInfoGame ℕ} (τ : PerfectInfoGame.Profile t) (h : τ.IsBackwardInduction) :
    τ.IsSubgamePerfect :=
  (PerfectInfoGame.Profile.isSubgamePerfect_iff_isBackwardInduction τ).2 h

end MathlibExtTest.GameTheory.SubgamePerfectEquilibrium
