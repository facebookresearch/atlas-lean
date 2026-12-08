/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.DiscountedRepeatedGame
public import MathlibExt.GameTheory.IndirectInvasion
public import MathlibExt.GameTheory.PrisonersDilemmaStageGame
public import MathlibExt.Analysis.SpecificLimits.DiscountedGeometricSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Grim trigger as a subgame-perfect equilibrium of the discounted prisoner's dilemma

The players are `0` and `1`. Each player cooperates (`true`) or defects (`false`) at every
date, and the whole action profile is publicly observed before the next date. The stage game is
the symmetric two-player game `EvolutionaryGame.symmetricGame g.stage` of the prisoner's dilemma
payoffs `RepeatedPrisonersDilemma.Payoffs.stage`: player `0` receives `g.stage (a 0) (a 1)` and
player `1` receives `g.stage (a 1) (a 0)`.

Grim trigger is defined here as a pure profile on *all* finite public histories, not as an
automaton with stipulated values. Its state at a history is obtained by folding the transition
`GrimState.next` over the history, oldest date first. Both players cooperate exactly at the
pristine histories, those in which everybody always cooperated. One defection by anybody moves
the state to punishment, and no later cooperation brings it back.

The payoff of a profile is the normalized discounted sum of the stage payoffs of the actual
continuation play (`DiscountedRepeatedGame.value`). For `0 ≤ δ < 1`, `value_grim` computes
this series and shows that it equals the value that `RepeatedPrisonersDilemma.GrimState.value`
attaches to the folded state, and `oneShot_grim_iff` turns the one-period test along every
history into the automaton inequalities `RepeatedPrisonersDilemma.OneShotIncentives`.

For `(T, R, P, S) = (5, 3, 1, 0)` and `0 ≤ δ < 1` the two automaton inequalities are explicit.
In the cooperative state, defecting once gives `(1 - δ) 5 + δ 1` against `3`, so the test is
`5 - 4δ ≤ 3`, that is `1/2 ≤ δ`. In the punishment state, cooperating once gives
`(1 - δ) 0 + δ 1` against `1`, so the test is `δ ≤ 1`, which always holds.

## Main results

* `GrimTriggerEquilibrium.state_eq_coop_iff`: the folded state is cooperative exactly at the
  pristine histories.
* `GrimTriggerEquilibrium.state_append_of_eq_punish`: punishment is absorbing for every
  continuation, whoever cooperates afterwards.
* `GrimTriggerEquilibrium.value_eq_of_payoff_eq`: for `0 ≤ δ < 1`, a constant realized payoff
  stream has that constant as its normalized value.
* `GrimTriggerEquilibrium.value_grim`: for `0 ≤ δ < 1`, the actual normalized discounted
  payoff of grim trigger from any history is `R` in the cooperative state and `P` in the
  punishment state.
* `GrimTriggerEquilibrium.oneShot_grim_iff`: for `0 ≤ δ < 1`, the one-period test along all
  histories is equivalent to the automaton's one-shot incentive inequalities.
* `GrimTriggerEquilibrium.grim_isSubgamePerfect_iff`: with `S ≤ P` and `0 ≤ δ < 1`, grim
  trigger is subgame perfect against arbitrary contingent deviations if and only if the
  criterion `T - R ≤ δ (T - P)` holds. It is a lower bound on `δ` when `T > P`, an upper bound
  when `T < P`, and independent of `δ` when `T = P`.
* `GrimTriggerEquilibrium.grim_isSubgamePerfect_iff_half_le`: for `(T, R, P, S) = (5, 3, 1, 0)`
  and `0 ≤ δ < 1`, grim trigger is subgame perfect if and only if `1/2 ≤ δ`; the threshold is
  attained.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press (1994), Chapter 8.
-/

@[expose] public section

namespace MathlibExt.GameTheory.GrimTriggerEquilibrium

open MathlibExt.GameTheory MathlibExt.GameTheory.DiscountedRepeatedGame
open MathlibExt.GameTheory.EvolutionaryGame (symmetricGame)
open MathlibExt.GameTheory.RepeatedPrisonersDilemma MathlibExt.DiscountedSum

/-- Public histories of the prisoner's dilemma: each player's action is `true` (cooperate) or
`false` (defect). -/
local notation "PDHistory" => History (fun _ : Fin 2 => Bool)

/-- The grim-trigger state reached after a public history, folding the automaton
transition over the history from its oldest date to its newest. -/
def state (h : PDHistory) : GrimState :=
  h.foldr (fun b s => s.next (b 0) (b 1)) .coop

/-- Grim trigger as a pure profile: at every history both players take the action of the
folded state. -/
def grim : Policy (fun _ : Fin 2 => Bool) := fun h _ => (state h).action

@[simp]
theorem state_nil : state [] = .coop := rfl

@[simp]
theorem state_cons (b : Joint (fun _ : Fin 2 => Bool)) (h : PDHistory) :
    state (b :: h) = (state h).next (b 0) (b 1) := rfl

theorem grim_apply (h : PDHistory) (i : Fin 2) : grim h i = (state h).action := rfl

/-- The automaton transition treats the two players alike. -/
theorem next_comm (s : GrimState) (x y : Bool) : s.next x y = s.next y x := by
  cases s <;> cases x <;> cases y <;> rfl

@[simp]
theorem next_punish (x y : Bool) : GrimState.punish.next x y = .punish := by
  cases x <;> cases y <;> rfl

/-- **Cooperation iff pristine.** The state is cooperative exactly when every past
date saw both players cooperate. -/
theorem state_eq_coop_iff (h : PDHistory) :
    state h = .coop ↔ ∀ b ∈ h, b 0 = true ∧ b 1 = true := by
  induction h with
  | nil => simp
  | cons b t ih =>
    rw [state_cons, List.forall_mem_cons, ← ih]
    generalize state t = s
    generalize b 0 = x
    generalize b 1 = y
    cases s <;> cases x <;> cases y <;> decide

/-- Grim trigger prescribes cooperation for player `i` exactly at pristine histories. -/
theorem grim_apply_eq_true_iff (h : PDHistory) (i : Fin 2) :
    grim h i = true ↔ ∀ b ∈ h, b 0 = true ∧ b 1 = true := by
  rw [grim_apply, ← state_eq_coop_iff]
  generalize state h = s
  cases s <;> simp [GrimState.action]

/-- **Punishment is absorbing.** Once the state is punishment, it stays punishment after any
further dates, including dates of mutual cooperation. -/
theorem state_append_of_eq_punish (h' : PDHistory) {h : PDHistory}
    (hp : state h = .punish) : state (h' ++ h) = .punish := by
  induction h' with
  | nil => exact hp
  | cons b t ih => rw [List.cons_append, state_cons, ih, next_punish]

/-- Following grim trigger for one date does not change the state. -/
@[simp]
theorem state_grim_cons (h : PDHistory) : state (grim h :: h) = state h := by
  rw [state_cons, grim_apply, grim_apply]
  cases state h <;> rfl

/-- The state stays constant along the play that grim trigger generates. -/
@[simp]
theorem state_historyAt_grim (h : PDHistory) (n : ℕ) :
    state (historyAt grim h n) = state h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => rw [historyAt, ih, state_grim_cons]

/-- On the path of grim trigger each player receives the automaton value of the state at
every date. -/
theorem payoff_grim_historyAt (g : Payoffs) (h : PDHistory) (n : ℕ) (i : Fin 2) :
    (symmetricGame g.stage).payoff i (grim (historyAt grim h n)) = GrimState.value g (state h) := by
  simp only [symmetricGame, grim_apply, state_historyAt_grim, ite_self]
  cases state h <;> rfl

/-- A continuation whose realized stage payoff is the constant `c` at every date has normalized
value `c`, for `0 ≤ δ < 1`. -/
theorem value_eq_of_payoff_eq {ι : Type*} {A : ι → Type*} {G : StrategicGame ι A} {δ : ℝ}
    (hδ : 0 ≤ δ) (h1 : δ < 1) {σ : Policy A} {h : History A} {i : ι} {c : ℝ}
    (hc : ∀ n, G.payoff i (σ (historyAt σ h n)) = c) : value G δ σ h i = c := by
  have hq : |δ| < 1 := by rwa [abs_of_nonneg hδ]
  rw [value, funext hc, ← discountedGeometricSum, discountedGeometricSum_eq hq,
    mul_div_cancel₀ c (sub_pos.mpr h1).ne']

/-- **Actual value of grim trigger.** For `0 ≤ δ < 1`, the normalized discounted payoff of the
actual continuation play of grim trigger from any history `h` equals the automaton value of the
folded state: `R` at pristine histories and `P` otherwise. -/
theorem value_grim (g : Payoffs) {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ < 1) (h : PDHistory)
    (i : Fin 2) : value (symmetricGame g.stage) δ grim h i = GrimState.value g (state h) :=
  value_eq_of_payoff_eq hδ h1 (payoff_grim_historyAt g h · i)

/-- Every automaton state is the folded state of some history. -/
theorem state_surjective : Function.Surjective state
  | .coop => ⟨[], rfl⟩
  | .punish => ⟨[fun _ => false], rfl⟩

/-- For `0 ≤ δ < 1`, the one-period test at history `h` for player `i` and action `a` is the
automaton inequality at the folded state of `h`. -/
theorem oneShot_grim_at_iff (g : Payoffs) {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ < 1)
    (h : PDHistory) (i : Fin 2) (a : Bool) :
    ((1 - δ) * (symmetricGame g.stage).payoff i (Function.update (grim h) i a) +
        δ * value (symmetricGame g.stage) δ grim (Function.update (grim h) i a :: h) i ≤
        value (symmetricGame g.stage) δ grim h i) ↔
      (1 - δ) * g.stage a (state h).action +
          δ * GrimState.value g ((state h).next a (state h).action) ≤
        GrimState.value g (state h) := by
  rw [value_grim g hδ h1, value_grim g hδ h1, state_cons]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · simp only [symmetricGame, ite_true, Function.update_self,
      Function.update_of_ne h10, grim_apply]
  · simp only [symmetricGame, h10, ite_false, Function.update_self,
      Function.update_of_ne h10.symm, grim_apply]
    rw [next_comm]

/-- **The one-period test of grim trigger is the automaton test.** For `0 ≤ δ < 1`, grim
trigger passes the one-period test after every public history, for both players, if and only
if it satisfies the one-shot incentive inequalities of the two-state automaton. -/
theorem oneShot_grim_iff (g : Payoffs) {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ < 1) :
    OneShot (symmetricGame g.stage) δ grim ↔ OneShotIncentives g δ := by
  constructor
  · intro H s a
    obtain ⟨h, rfl⟩ := state_surjective s
    exact (oneShot_grim_at_iff g hδ h1 h 0 a).1 (H h 0 a)
  · intro H h i a
    exact (oneShot_grim_at_iff g hδ h1 h i a).2 (H (state h) a)

/-- **The one-period test in closed form.** If `S ≤ P` and `0 ≤ δ < 1`, grim trigger passes the
one-period test after every history if and only if `T - R ≤ δ (T - P)`. -/
theorem oneShot_grim_iff_le (g : Payoffs) (hPS : g.sucker ≤ g.punishment) {δ : ℝ}
    (hδ : 0 ≤ δ) (h1 : δ < 1) :
    OneShot (symmetricGame g.stage) δ grim ↔
      g.temptation - g.reward ≤ δ * (g.temptation - g.punishment) :=
  (oneShot_grim_iff g hδ h1).trans (oneShotIncentives_iff g hPS h1.le)

/-- The stage payoffs are bounded by the sum of the absolute values of the four payoffs. -/
theorem abs_payoff_le (g : Payoffs) (i : Fin 2) (a : Joint (fun _ : Fin 2 => Bool)) :
    |(symmetricGame g.stage).payoff i a| ≤
      |g.temptation| + |g.reward| + |g.punishment| + |g.sucker| := by
  have := abs_nonneg g.temptation
  have := abs_nonneg g.reward
  have := abs_nonneg g.punishment
  have := abs_nonneg g.sucker
  have key : ∀ x y : Bool, |g.stage x y| ≤
      |g.temptation| + |g.reward| + |g.punishment| + |g.sucker| := by
    intro x y
    cases x <;> cases y <;> simp only [Payoffs.stage] <;> linarith
  simp only [EvolutionaryGame.symmetricGame]
  split_ifs
  · exact key _ _
  · exact key _ _

/-- **The subgame-perfection criterion for grim trigger.** If `S ≤ P` and `0 ≤ δ < 1`, grim
trigger is a subgame-perfect equilibrium of the discounted repeated game (no player gains from
any full contingent deviation after any history) if and only if `T - R ≤ δ (T - P)`. When
`T > P` this is the lower bound `(T - R) / (T - P) ≤ δ`; when `T < P` it is an upper bound on
`δ`; when `T = P` it does not depend on `δ`. -/
theorem grim_isSubgamePerfect_iff (g : Payoffs) (hPS : g.sucker ≤ g.punishment) {δ : ℝ}
    (hδ : 0 ≤ δ) (h1 : δ < 1) :
    IsSubgamePerfect (symmetricGame g.stage) δ grim ↔
      g.temptation - g.reward ≤ δ * (g.temptation - g.punishment) :=
  (isSubgamePerfect_iff_oneShot (symmetricGame g.stage) hδ h1 (abs_payoff_le g) grim).trans
    (oneShot_grim_iff_le g hPS hδ h1)

/-- **Grim trigger in the `(5, 3, 1, 0)` prisoner's dilemma.** For `0 ≤ δ < 1`, grim trigger
is subgame perfect if and only if `1/2 ≤ δ`. -/
theorem grim_isSubgamePerfect_iff_half_le {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ < 1) :
    IsSubgamePerfect (symmetricGame Payoffs.classic.stage) δ grim ↔ 1 / 2 ≤ δ := by
  rw [grim_isSubgamePerfect_iff Payoffs.classic (by norm_num [Payoffs.classic]) hδ h1]
  simp only [Payoffs.classic]
  constructor <;> intro h <;> linarith

end MathlibExt.GameTheory.GrimTriggerEquilibrium
