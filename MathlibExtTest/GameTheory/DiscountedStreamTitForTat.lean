/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PrisonersDilemmaStageGame
public import MathlibExtTest.GameTheory.DiscountedStreamExercises
import Mathlib.Tactic.NormNum

/-! A client of `MathlibExt.GameTheory.DiscountedRepeatedGame` and the canonical prisoner's dilemma
stage game `EvolutionaryGame.symmetricGame Payoffs.classic.stage` on `Fin 2` players with payoffs
`Payoffs.classic = (5, 3, 1, 0)` and actions `Bool` (`true` = cooperate, `false` = defect).
Player `0` alternates cooperate, defect, cooperate, … whatever happens; player `1` plays
tit-for-tat: cooperate first, then player `0`'s previous action. The realized public history is
derived by the recursion `historyAt`. From date `1` on play alternates `(D, C)` and `(C, D)`, so
player `0` receives `3, 5, 0, 5, 0, …` and player `1` receives `3, 0, 5, 0, 5, …`. For `0 ≤ δ < 1`
their normalized values are `(1 - δ) * 3 + δ * (5 / (1 + δ))` and
`(1 - δ) * 3 + δ * (5 * δ / (1 + δ))`, which are `19/6` and `7/3` at `δ = 1/2`.

Source: M. Osborne and A. Rubinstein, *A Course in Game Theory* (MIT Press, 1994), §8.3,
Definition 137.1 and the discounting criterion. -/

@[expose] public section

namespace MathlibExtTest.GameTheory.DiscountedStreamTitForTat

open MathlibExt.DiscountedSum MathlibExt.GameTheory MathlibExt.GameTheory.EvolutionaryGame
open MathlibExt.GameTheory.DiscountedRepeatedGame MathlibExt.GameTheory.RepeatedPrisonersDilemma
open MathlibExtTest.GameTheory.DiscountedStreamExercises

/-- The per-player action type of the two-player game on `Fin 2`: `Bool`
(`true` = cooperate, `false` = defect). -/
abbrev PDActions (_ : Fin 2) : Type := Bool

/-- Player `0` cooperates exactly at even dates, the date being the length of the history;
player `1` plays tit-for-tat against player `0`. -/
def alternatorVsTitForTat : Policy PDActions := fun h i =>
  if i = 0 then
    decide (Even h.length)
  else
    match h with
    | [] => true
    | a :: _ => a 0

theorem historyAt_succ (σ : Policy PDActions) :
    ∀ (h : History PDActions) (n : ℕ),
      historyAt σ h (n + 1) = σ (historyAt σ h n) :: historyAt σ h n
  | _, 0 => rfl
  | h, n + 1 => by
    rw [historyAt, historyAt_succ σ _ n]
    rfl

theorem length_historyAt (σ : Policy PDActions) :
    ∀ (h : History PDActions) (t : ℕ), (historyAt σ h t).length = h.length + t
  | _, 0 => rfl
  | h, t + 1 => by
    rw [historyAt, length_historyAt σ _ t, List.length_cons]
    omega

/-- The realized play for five periods, derived by recursion: `(C, C)`, `(D, C)`, `(C, D)`,
`(D, C)`, `(C, D)`, as pairs `(player 0, player 1)`. -/
theorem realized_five :
    (List.range 5).map (fun t =>
      (alternatorVsTitForTat (historyAt alternatorVsTitForTat [] t) 0,
        alternatorVsTitForTat (historyAt alternatorVsTitForTat [] t) 1)) =
      [(true, true), (false, true), (true, false), (false, true), (true, false)] := by
  decide

/-- The realized action of player `0` (alternator) at date `t` is cooperate iff `t` is even. -/
theorem realized_zero (t : ℕ) :
    alternatorVsTitForTat (historyAt alternatorVsTitForTat [] t) 0 = decide (Even t) := by
  simp [alternatorVsTitForTat, length_historyAt]

/-- From date `1` on, player `1` (tit-for-tat) copies player `0`'s previous action. -/
theorem realized_one_succ (k : ℕ) :
    alternatorVsTitForTat (historyAt alternatorVsTitForTat [] (k + 1)) 1 = decide (Even k) := by
  rw [historyAt_succ]
  simp only [alternatorVsTitForTat, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  exact realized_zero k

/-- Player `0`'s realized stream is `3` followed by `5, 0, 5, 0, …`. -/
theorem stream_zero :
    (fun t => (symmetricGame Payoffs.classic.stage).payoff 0
      (alternatorVsTitForTat (historyAt alternatorVsTitForTat [] t))) =
      fun t => if t = 0 then 3 else fiveZero (t - 1) := by
  funext t
  rcases t with _ | k
  · rfl
  · change Payoffs.classic.stage
        (alternatorVsTitForTat (historyAt alternatorVsTitForTat [] (k + 1)) 0)
        (alternatorVsTitForTat (historyAt alternatorVsTitForTat [] (k + 1)) 1) = _
    rw [realized_zero, realized_one_succ]
    by_cases hk : Even k <;>
      simp [hk, Nat.even_add_one, Payoffs.stage, Payoffs.classic, fiveZero]

/-- Player `1`'s realized stream is `3` followed by `0, 5, 0, 5, …`. -/
theorem stream_one :
    (fun t => (symmetricGame Payoffs.classic.stage).payoff 1
      (alternatorVsTitForTat (historyAt alternatorVsTitForTat [] t))) =
      fun t => if t = 0 then 3 else zeroFive (t - 1) := by
  funext t
  rcases t with _ | k
  · rfl
  · change Payoffs.classic.stage
        (alternatorVsTitForTat (historyAt alternatorVsTitForTat [] (k + 1)) 1)
        (alternatorVsTitForTat (historyAt alternatorVsTitForTat [] (k + 1)) 0) = _
    rw [realized_zero, realized_one_succ]
    by_cases hk : Even k <;>
      simp [hk, Nat.even_add_one, Payoffs.stage, Payoffs.classic, zeroFive]

/-- **E9.2, player `0` (alternator).** For `0 ≤ δ < 1` the normalized value is
`(1 - δ) * 3 + δ * (5 / (1 + δ))`. -/
theorem value_zero {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    value (symmetricGame Payoffs.classic.stage) δ alternatorVsTitForTat [] 0 =
      (1 - δ) * 3 + δ * (5 / (1 + δ)) := by
  unfold value
  rw [stream_zero, discountedValue_eq_head_add h0 h1 (M := 5)]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [← fiveZero_value h0 h1]
    ring
  · intro t
    split_ifs
    · norm_num
    · exact fiveZero_bound _

/-- **E9.2, player `1` (tit-for-tat).** For `0 ≤ δ < 1` the normalized value is
`(1 - δ) * 3 + δ * (5 * δ / (1 + δ))`. -/
theorem value_one {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    value (symmetricGame Payoffs.classic.stage) δ alternatorVsTitForTat [] 1 =
      (1 - δ) * 3 + δ * (5 * δ / (1 + δ)) := by
  unfold value
  rw [stream_one, discountedValue_eq_head_add h0 h1 (M := 5)]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [← zeroFive_value h0 h1]
    ring
  · intro t
    split_ifs
    · norm_num
    · exact zeroFive_bound _

/-- **E9.2 at `δ = 1/2`.** Player `0` (alternator) gets `19/6` and player `1` (tit-for-tat) gets
`7/3`. -/
theorem values_at_half :
    value (symmetricGame Payoffs.classic.stage) (1 / 2) alternatorVsTitForTat [] 0 = 19 / 6 ∧
      value (symmetricGame Payoffs.classic.stage) (1 / 2) alternatorVsTitForTat [] 1 = 7 / 3 := by
  rw [value_zero (by norm_num) (by norm_num), value_one (by norm_num) (by norm_num)]
  constructor <;> norm_num

/-- At `δ = 0` both players are worth their date-`0` payoff `R = 3`. -/
theorem values_at_zero :
    value (symmetricGame Payoffs.classic.stage) 0 alternatorVsTitForTat [] 0 = 3 ∧
      value (symmetricGame Payoffs.classic.stage) 0 alternatorVsTitForTat [] 1 = 3 := by
  unfold value
  rw [value_at_zero, value_at_zero]
  constructor <;> simp [alternatorVsTitForTat, historyAt, symmetricGame, Payoffs.stage,
    Payoffs.classic]

end MathlibExtTest.GameTheory.DiscountedStreamTitForTat
