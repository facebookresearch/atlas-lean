/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.IteratedGameMeanDistribution
import Mathlib.Tactic.FinCases

/-!
# Pure strategies in the iterated prisoner's dilemma

A behaviour strategy of the iterated prisoner's dilemma (`IteratedGameMeanDistribution.Strategy`)
gives, after every history of earlier outcomes read from its own side, a probability of
cooperating. It is pure (`IsPure`) when every such probability is `0` or `1`, so that it maps
each history to an action. Two pure strategies play deterministically: `play σ τ t` is the
outcome of round `t`, read from player I's side, and the round distribution
`outcomeDist σ τ t` puts all its weight on it.

## Definitions

* `IsPure σ`: the strategy `σ` is pure.
* `play σ τ t`: the outcome of round `t` of the play of `σ` against `τ`.

## Implementation notes

* `PureStrategy` is the type of pure strategies, and `ofAction c` the pure strategy that
  cooperates in round `t` after the history `h` exactly when `c t h` holds.
* `outcome σ τ t h` is the outcome of round `t` after the history `h` when each player cooperates
  exactly if its cooperation probability is `1`; `play` is defined through it (`play_eq`).
* `outcomeDist_of_isPure`: for pure strategies, `outcomeDist σ τ t` is the indicator of
  `play σ τ t`; so the play determines the discounted mean distribution
  (`discountedDist_eq_of_play_eq`, `dotProduct_discountedDist_of_isPure`).
* `play_eq_of_forall`: a sequence of outcomes that follows the rule of every round is the play.
* `play_congr`: two pairs of strategies that act alike after the histories of one play have the
  same play.
* `play_self`: a strategy that plays itself ends every round in mutual cooperation or mutual
  defection, and it cooperates exactly in the rounds that end in mutual cooperation
  (`coop_play_self_eq_one_iff`).
* `play_of_agree`: a strategy that acts as `σ` after every history of the play of `σ` against
  itself plays as `σ` against `σ`, against itself and as the co-player of `σ`.

## References

* J. García and M. van Veelen, "No Strategy Can Win in the Repeated Prisoner's Dilemma: Linking
  Game Theory and Computer Simulations", Frontiers in Robotics and AI 5 (2018) 102, Section 3.1
  (pure strategies as maps from histories to actions) and Section 3.3 (the actions that two
  strategies imply in each round); <https://doi.org/10.3389/frobt.2018.00102>.
-/

@[expose] public section

namespace Domains.Biology.Ecology.IteratedGamePureStrategy

open Finset
open Domains.Biology.Ecology.IteratedGameMeanDistribution

/-- **Pure strategy in the iterated prisoner's dilemma.** A behaviour strategy `σ`
(`IteratedGameMeanDistribution.Strategy`) is pure when, for every round `t` and every history `h`
of the outcomes of the earlier rounds, its probability of cooperating `σ.coop t h` is `0` or `1`.

Source: J. García and M. van Veelen, Frontiers in Robotics and AI 5 (2018) 102, Section 3.1 (a
pure strategy is a map from histories to actions). -/
def IsPure (σ : Strategy) : Prop :=
  ∀ t (h : Fin t → Fin 4), σ.coop t h = 0 ∨ σ.coop t h = 1

open Classical in
/- The strategy that cooperates in round `t` after the history `h` exactly when `c t h` holds. -/
noncomputable def ofAction (c : (t : ℕ) → (Fin t → Fin 4) → Prop) : Strategy where
  coop t h := if c t h then 1 else 0
  coop_mem t h := by split_ifs <;> simp

section OfAction

variable {c : (t : ℕ) → (Fin t → Fin 4) → Prop} {t : ℕ} {h : Fin t → Fin 4}

/- `ofAction c` cooperates after a history exactly when `c` holds there. -/
theorem ofAction_coop_eq_one_iff : (ofAction c).coop t h = 1 ↔ c t h := by
  simp only [ofAction]
  split_ifs with hc <;> simp [hc]

/- `ofAction c` is pure. -/
theorem isPure_ofAction (c : (t : ℕ) → (Fin t → Fin 4) → Prop) : IsPure (ofAction c) :=
  fun t h => by
    simp only [ofAction]
    split_ifs <;> simp

end OfAction

/- The pure strategies of the iterated prisoner's dilemma. -/
abbrev PureStrategy : Type := {σ : Strategy // IsPure σ}

instance : Nonempty PureStrategy :=
  ⟨⟨ofAction fun _ _ => True, isPure_ofAction _⟩⟩

/- A pure strategy that does not cooperate with probability `1` cooperates with probability `0`. -/
theorem IsPure.coop_eq_zero {σ : Strategy} (hσ : IsPure σ) {t : ℕ} {h : Fin t → Fin 4}
    (h1 : σ.coop t h ≠ 1) : σ.coop t h = 0 :=
  (hσ t h).resolve_right h1

/- Two pure strategies cooperate with the same probability after two histories exactly when
each cooperates with probability `1` if the other does. -/
theorem IsPure.coop_eq_coop_iff {σ σ' : Strategy} (hσ : IsPure σ) (hσ' : IsPure σ') {t t' : ℕ}
    {h : Fin t → Fin 4} {h' : Fin t' → Fin 4} :
    σ.coop t h = σ'.coop t' h' ↔ (σ.coop t h = 1 ↔ σ'.coop t' h' = 1) := by
  rcases hσ t h with h1 | h1 <;> rcases hσ' t' h' with h2 | h2 <;> simp [h1, h2]

/-! ### The outcome of a round and the play -/

/- The outcome of round `t` after the history `h`, read from player I's side, when player I
cooperates exactly if `σ.coop t h = 1` and player II exactly if its cooperation probability after
the history read from its own side (`CD` and `DC` exchanged) is `1`: `0 = CC`, `1 = CD`,
`2 = DC`, `3 = DD`. -/
noncomputable def outcome (σ τ : Strategy) (t : ℕ) (h : Fin t → Fin 4) : Fin 4 :=
  if σ.coop t h = 1 then (if τ.coop t (Equiv.swap 1 2 ∘ h) = 1 then 0 else 1)
  else (if τ.coop t (Equiv.swap 1 2 ∘ h) = 1 then 2 else 3)

/-- **Play of two strategies in the iterated prisoner's dilemma.** For a strategy `σ` of player I
and a strategy `τ` of player II, `play σ τ t` is the outcome of round `t`, read from player I's
side (`0 = CC`, `1 = CD`, `2 = DC`, `3 = DD`, player I's action first), defined by recursion on
`t`: with `h` the outcomes `play σ τ 0, …, play σ τ (t - 1)` of the earlier rounds, player I
cooperates in round `t` exactly when `σ.coop t h = 1`, and player II exactly when
`τ.coop t h' = 1`, where `h'` is `h` with `CD` and `DC` exchanged.

Source: J. García and M. van Veelen, Frontiers in Robotics and AI 5 (2018) 102, Section 3.1 (the
history of the actions of the earlier rounds) and Section 3.3 (the actions that the unfolding of
two strategies implies in each round); the recursion through cooperation probabilities is
derived here. -/
noncomputable def play (σ τ : Strategy) (t : ℕ) : Fin 4 :=
  outcome σ τ t fun i => play σ τ i
termination_by t
decreasing_by exact i.isLt

variable {σ τ σ' τ' : Strategy}

/- The equation that defines the play. -/
theorem play_eq (σ τ : Strategy) (t : ℕ) : play σ τ t = outcome σ τ t fun i => play σ τ i := by
  rw [play]

/- Player I cooperates in a round exactly when the round ends in `CC` or `CD`. -/
theorem outcome_eq_zero_or_one_iff (σ τ : Strategy) (t : ℕ) (h : Fin t → Fin 4) :
    (outcome σ τ t h = 0 ∨ outcome σ τ t h = 1) ↔ σ.coop t h = 1 := by
  unfold outcome
  split_ifs <;> simp_all

/- Player II cooperates in a round exactly when the round ends in `CC` or `DC`. -/
theorem outcome_eq_zero_or_two_iff (σ τ : Strategy) (t : ℕ) (h : Fin t → Fin 4) :
    (outcome σ τ t h = 0 ∨ outcome σ τ t h = 2) ↔ τ.coop t (Equiv.swap 1 2 ∘ h) = 1 := by
  unfold outcome
  split_ifs <;> simp_all

/- The outcome of a round from the two players' actions. -/
theorem outcome_eq_zero {t : ℕ} {h : Fin t → Fin 4} (hσ : σ.coop t h = 1)
    (hτ : τ.coop t (Equiv.swap 1 2 ∘ h) = 1) : outcome σ τ t h = 0 := by
  simp [outcome, hσ, hτ]

theorem outcome_eq_one {t : ℕ} {h : Fin t → Fin 4} (hσ : σ.coop t h = 1)
    (hτ : τ.coop t (Equiv.swap 1 2 ∘ h) ≠ 1) : outcome σ τ t h = 1 := by
  simp [outcome, hσ, hτ]

theorem outcome_eq_two {t : ℕ} {h : Fin t → Fin 4} (hσ : σ.coop t h ≠ 1)
    (hτ : τ.coop t (Equiv.swap 1 2 ∘ h) = 1) : outcome σ τ t h = 2 := by
  simp [outcome, hσ, hτ]

theorem outcome_eq_three {t : ℕ} {h : Fin t → Fin 4} (hσ : σ.coop t h ≠ 1)
    (hτ : τ.coop t (Equiv.swap 1 2 ∘ h) ≠ 1) : outcome σ τ t h = 3 := by
  simp [outcome, hσ, hτ]

/- When player II defects, the round ends in `CD` or `DD`. -/
theorem outcome_eq_one_or_three {t : ℕ} {h : Fin t → Fin 4}
    (hτ : τ.coop t (Equiv.swap 1 2 ∘ h) ≠ 1) : outcome σ τ t h = 1 ∨ outcome σ τ t h = 3 := by
  unfold outcome
  split_ifs <;> simp_all

/- A sequence of outcomes that follows the rule of every round is the play. -/
theorem play_eq_of_forall {f : ℕ → Fin 4} (hf : ∀ t, outcome σ τ t (fun i => f i) = f t) :
    play σ τ = f := by
  funext t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [play_eq, ← hf t]
    congr 1
    funext i
    exact ih i i.isLt

/- Two pairs of strategies that act alike after the histories of the play of `σ` against `τ` have
the same play. -/
theorem play_congr
    (hσ : ∀ t, σ'.coop t (fun i : Fin t => play σ τ i) = σ.coop t (fun i : Fin t => play σ τ i))
    (hτ : ∀ t, τ'.coop t (Equiv.swap 1 2 ∘ fun i : Fin t => play σ τ i) =
      τ.coop t (Equiv.swap 1 2 ∘ fun i : Fin t => play σ τ i)) :
    play σ' τ' = play σ τ :=
  play_eq_of_forall fun t => by
    rw [play_eq σ τ t]
    simp only [outcome, hσ t, hτ t]

/-! ### Pure strategies play deterministically -/

/- A history of `t + 1` rounds is the first `t + 1` values of `f` exactly when its first `t`
rounds are those of `f` and its last round is `f t`. -/
private theorem eq_fun_succ_iff {t : ℕ} (h : Fin (t + 1) → Fin 4) (f : ℕ → Fin 4) :
    h = (fun i : Fin (t + 1) => f i) ↔
      Fin.init h = (fun i : Fin t => f i) ∧ h (Fin.last t) = f t := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using h₂
    · simpa [Fin.init] using congrFun h₁ j

/- For pure strategies, the weight of an outcome after a history is `1` for the outcome of that
round and `0` for the others. -/
theorem stepProb_of_isPure (hσ : IsPure σ) (hτ : IsPure τ) (t : ℕ) (h : Fin t → Fin 4)
    (o : Fin 4) : stepProb σ τ t h o = if o = outcome σ τ t h then 1 else 0 := by
  rcases hσ t h with h₁ | h₁ <;> rcases hτ t (Equiv.swap 1 2 ∘ h) with h₂ | h₂ <;>
    fin_cases o <;> simp [stepProb, outcome, h₁, h₂]

/- For pure strategies, the weight of a history is `1` for the history of the play and `0` for
the others. -/
theorem histProb_of_isPure (hσ : IsPure σ) (hτ : IsPure τ) :
    ∀ (t : ℕ) (h : Fin t → Fin 4),
      histProb σ τ t h = if h = (fun i : Fin t => play σ τ i) then 1 else 0
  | 0, h => by
    rw [histProb_zero]
    split_ifs with h₀
    · rfl
    · exact absurd (Subsingleton.elim _ _) h₀
  | t + 1, h => by
    rw [histProb, histProb_of_isPure hσ hτ t, stepProb_of_isPure hσ hτ]
    simp only [eq_fun_succ_iff]
    by_cases hi : Fin.init h = fun i : Fin t => play σ τ i
    · have ho : outcome σ τ t (Fin.init h) = play σ τ t := by rw [hi, ← play_eq]
      rw [ho]
      simp [hi]
    · simp [hi]

/- For pure strategies, the outcome of round `t` is `play σ τ t`. -/
theorem outcomeDist_of_isPure (hσ : IsPure σ) (hτ : IsPure τ) (t : ℕ) (o : Fin 4) :
    outcomeDist σ τ t o = if o = play σ τ t then 1 else 0 := by
  unfold outcomeDist
  simp only [histProb_of_isPure hσ hτ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [stepProb_of_isPure hσ hτ, ← play_eq]

/- Two pairs of pure strategies with the same play have the same discounted mean distribution. -/
theorem discountedDist_eq_of_play_eq (hσ : IsPure σ) (hτ : IsPure τ) (hσ' : IsPure σ')
    (hτ' : IsPure τ') (hp : play σ' τ' = play σ τ) (δ : ℝ) :
    discountedDist σ' τ' δ = discountedDist σ τ δ := by
  funext o
  simp only [discountedDist_apply, outcomeDist_of_isPure hσ' hτ', outcomeDist_of_isPure hσ hτ, hp]

/- For pure strategies and `0 ≤ δ < 1`, the discounted mean of a vector `c` over the outcomes is
`(1 - δ) ∑' t, δ ^ t c (play σ τ t)`. -/
theorem dotProduct_discountedDist_of_isPure (hσ : IsPure σ) (hτ : IsPure τ) {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (c : Fin 4 → ℝ) :
    discountedDist σ τ δ ⬝ᵥ c = (1 - δ) * ∑' t, δ ^ t * c (play σ τ t) := by
  rw [dotProduct_comm, dotProduct_discountedDist σ τ c hδ₀ hδ₁]
  congr 2
  funext t
  simp [dotProduct, outcomeDist_of_isPure hσ hτ]

/-! ### A strategy playing itself -/

/- Exchanging `CD` and `DC` fixes `CC` and `DD`. The first is a copy of the private
`IteratedGameMeanDistribution.swap_zero`. -/
private theorem swap_zero : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide

private theorem swap_three : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide

/- A history in which every round ended in mutual cooperation or mutual defection reads the same
from both sides. -/
theorem swap_comp_eq_self {t : ℕ} {h : Fin t → Fin 4} (hh : ∀ i, h i = 0 ∨ h i = 3) :
    Equiv.swap 1 2 ∘ h = h := by
  funext i
  rcases hh i with h' | h' <;> simp [h', swap_zero, swap_three]

/- A strategy that plays itself ends every round in mutual cooperation or mutual defection. -/
theorem play_self (σ : Strategy) (t : ℕ) : play σ σ t = 0 ∨ play σ σ t = 3 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have hs : Equiv.swap 1 2 ∘ (fun i : Fin t => play σ σ i) = fun i : Fin t => play σ σ i :=
      swap_comp_eq_self fun i => ih i i.isLt
    rw [play_eq]
    unfold outcome
    rw [hs]
    split_ifs <;> simp_all

/- In the play of a strategy against itself, player II reads the history as player I does. -/
theorem swap_comp_play_self (σ : Strategy) (t : ℕ) :
    Equiv.swap 1 2 ∘ (fun i : Fin t => play σ σ i) = fun i : Fin t => play σ σ i :=
  swap_comp_eq_self fun i => play_self σ i

/- A strategy that plays itself cooperates exactly in the rounds that end in mutual
cooperation. -/
theorem coop_play_self_eq_one_iff (σ : Strategy) (t : ℕ) :
    σ.coop t (fun i : Fin t => play σ σ i) = 1 ↔ play σ σ t = 0 := by
  rw [play_eq σ σ t]
  unfold outcome
  rw [swap_comp_play_self]
  split_ifs <;> simp_all

/- A strategy that acts as `σ` after every history of the play of `σ` against itself plays as
`σ` against `σ`, against itself and as the co-player of `σ`. -/
theorem play_of_agree {σ σ' : Strategy}
    (h : ∀ t, σ'.coop t (fun i : Fin t => play σ σ i) = σ.coop t (fun i : Fin t => play σ σ i)) :
    play σ' σ = play σ σ ∧ play σ σ' = play σ σ ∧ play σ' σ' = play σ σ := by
  have hτ : ∀ t, σ'.coop t (Equiv.swap 1 2 ∘ fun i : Fin t => play σ σ i) =
      σ.coop t (Equiv.swap 1 2 ∘ fun i : Fin t => play σ σ i) := fun t => by
    rw [swap_comp_play_self]
    exact h t
  exact ⟨play_congr h fun _ => rfl, play_congr (fun _ => rfl) hτ, play_congr h hτ⟩

end Domains.Biology.Ecology.IteratedGamePureStrategy
