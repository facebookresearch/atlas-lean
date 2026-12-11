/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StrategicGame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finitely repeated games with perfect public monitoring

A stage game `G : StrategicGame ι A` is played in `N` rounds. In each round the players choose
actions simultaneously, and at the end of the round every player observes the whole stage
profile. A public history is the list of stage profiles played so far, most recent first, so a
history of length `k` is a node at which `k` rounds have been played. A pure strategy of player
`i` chooses an action of `i` after every history, including histories that the profile never
reaches. A player's payoff is the undiscounted sum of the stage payoffs.

Every history `h` of length at most `N` is the root of a subgame (`FiniteRepetition.subgame`):
its strategic form has the full repeated-game strategies as strategy sets, and the payoff of a
profile is the cumulative payoff of the play that follows `h`, namely the realized past payoff
of `h` plus the continuation payoff of the remaining `N - h.length` rounds. A profile is a
subgame-perfect equilibrium (`FiniteRepetition.IsSubgamePerfect`) when it is a Nash equilibrium
of every such subgame. A deviation is an arbitrary full strategy that may change play at any
number of later histories; the one-round tests below are theorems, not the definition.
Histories of length `N` or more are terminal or lie beyond the horizon: what a strategy prescribes
there never enters any payoff, so subgame perfection ignores it.

## Main results

* `FiniteRepetition.isSubgamePerfect_iff_oneShot`: the one-shot deviation principle for finite
  repetitions; a profile is subgame perfect exactly when, at every nonterminal history, no player
  gains by changing the current action alone and following the profile afterwards.
* `FiniteRepetition.subgame_isNash_iff_of_length_succ`: with one round left at `h`, each player's
  payoff is their past payoff plus their stage payoff at `play σ h`. Strategies are still full
  contingent plans. Thus `σ` is Nash in the subgame exactly when `play σ h` is Nash in the stage
  game.
* `FiniteRepetition.isSubgamePerfect_iff_play_eq_of_unique`: if the stage game has a unique pure
  Nash equilibrium `a`, then for every horizon `N` a profile is subgame perfect exactly when it
  plays `a` after every nonterminal history (proved by induction on the number of rounds left).
* `FiniteRepetition.exists_isSubgamePerfect`: playing a fixed stage Nash equilibrium after every
  history is subgame perfect, so a subgame-perfect equilibrium exists for every horizon whenever
  the stage game has a pure Nash equilibrium.
* `FiniteRepetition.isSubgamePerfect_zero`: with horizon zero there is no decision and every
  profile is subgame perfect.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, Section 8.2
  (repeated games), Section 8.10 (finitely repeated games), Lemma 98.2 (the one-deviation
  property of finite-horizon extensive games with perfect information) and Exercise 103.3 (its
  extension to extensive games with perfect information and simultaneous moves). The one-shot
  deviation principle here is proved directly for the repeated game.
* M. Yildiz, *14.12 Game Theory*, MIT, Fall 2012, Chapter 12, Section 12.1, Theorem 12.1 (a
  finitely repeated game whose stage game has a unique Nash equilibrium has a unique subgame-perfect
  equilibrium). `FiniteRepetition.isSubgamePerfect_iff_play_eq_of_unique` is its pure-strategy
  analogue: uniqueness is assumed among pure stage equilibria, and only pure profiles of the
  repeated game are considered.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FiniteRepetition

variable {ι : Type*} {A : ι → Type*}

/-- A public history: the stage profiles played so far, most recent first. -/
abbrev History (A : ι → Type*) : Type _ := List (∀ i, A i)

/-- A pure strategy of player `i` in the repeated game: an action after every public history,
including histories that are never reached. -/
abbrev Strategy (A : ι → Type*) (i : ι) : Type _ := History A → A i

/-- A pure strategy profile of the repeated game. -/
abbrev Profile (A : ι → Type*) : Type _ := ∀ i, Strategy A i

/-- The stage profile that `σ` prescribes after the history `h`. -/
def play (σ : Profile A) (h : History A) : ∀ i, A i := fun i => σ i h

variable (G : StrategicGame ι A)

/-- `contPayoff G σ i n h` is player `i`'s total stage payoff over the next `n` rounds when the
profile `σ` is played from the history `h` on. -/
def contPayoff (σ : Profile A) (i : ι) : ℕ → History A → ℝ
  | 0, _ => 0
  | n + 1, h => G.payoff i (play σ h) + contPayoff σ i n (play σ h :: h)

/-- `pastPayoff G i h` is player `i`'s total stage payoff over the rounds recorded in `h`. -/
def pastPayoff (i : ι) : History A → ℝ
  | [] => 0
  | a :: h => G.payoff i a + pastPayoff i h

/-- The subgame of the `N`-round repetition after the history `h`, in strategic form: strategies
are full repeated-game strategies, and the payoff of a profile is the cumulative payoff of the
whole play following `h`, the past payoff of `h` plus the continuation payoff of the
`N - h.length` remaining rounds. The root game is `subgame G N []`. -/
def subgame (N : ℕ) (h : History A) : StrategicGame ι (Strategy A) where
  payoff i σ := pastPayoff G i h + contPayoff G σ i (N - h.length) h
  strategy_nonempty i := (G.strategy_nonempty i).map fun a _ => a

/-- A (pure) subgame-perfect equilibrium of the `N`-round repetition: a Nash equilibrium of the
subgame after every history of length at most `N`, reached or not. Deviations are arbitrary full
strategies. The subgames after histories of length `N` are trivial, and histories longer than `N`
are ignored. -/
def IsSubgamePerfect [DecidableEq ι] (N : ℕ) (σ : Profile A) : Prop :=
  ∀ h : History A, h.length ≤ N → (subgame G N h).IsNash σ

variable {G}

@[simp]
theorem contPayoff_zero (σ : Profile A) (i : ι) (h : History A) : contPayoff G σ i 0 h = 0 :=
  rfl

theorem contPayoff_succ (σ : Profile A) (i : ι) (n : ℕ) (h : History A) :
    contPayoff G σ i (n + 1) h = G.payoff i (play σ h) + contPayoff G σ i n (play σ h :: h) :=
  rfl

/-- After a unilateral change of player `i`'s strategy, the current stage profile is the stage
profile of `σ` with `i`'s action replaced. -/
theorem play_update [DecidableEq ι] (σ : Profile A) (i : ι) (τ : Strategy A i) (h : History A) :
    play (Function.update σ i τ) h = Function.update (play σ h) i (τ h) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [play]
  · simp [play, Function.update_of_ne hj]

/-- The continuation payoff from `h` depends only on what the profile prescribes at histories at
least as long as `h`. -/
theorem contPayoff_congr {σ σ' : Profile A} (i : ι) :
    ∀ (n : ℕ) (h : History A),
      (∀ h' : History A, h.length ≤ h'.length → play σ h' = play σ' h') →
        contPayoff G σ i n h = contPayoff G σ' i n h
  | 0, _, _ => rfl
  | n + 1, h, hag => by
    have h0 := hag h le_rfl
    rw [contPayoff_succ, contPayoff_succ, h0]
    congr 1
    apply contPayoff_congr i n
    intro h' hh'
    apply hag
    simp only [List.length_cons] at hh'
    omega

/-- If the profile plays the stage profile `a` at every history whose length lies in the interval
from `h.length` to `h.length + n` (excluded), whether or not that history extends `h` or is
reached, then the continuation payoff of the next `n` rounds from `h` is `n` times the stage payoff
of `a`. -/
theorem contPayoff_eq_of_play_eq {σ : Profile A} {a : ∀ j, A j} (i : ι) :
    ∀ (n : ℕ) (h : History A),
      (∀ h' : History A, h.length ≤ h'.length → h'.length < h.length + n → play σ h' = a) →
        contPayoff G σ i n h = n * G.payoff i a
  | 0, _, _ => by simp
  | n + 1, h, hp => by
    have h0 : play σ h = a := hp h le_rfl (by omega)
    rw [contPayoff_succ, h0, contPayoff_eq_of_play_eq i n (a :: h) ?_]
    · push_cast
      ring
    · intro h' h1 h2
      simp only [List.length_cons] at h1 h2
      exact hp h' (by omega) (by omega)

/-- Nash equilibrium of a subgame compares continuation payoffs only: the realized past payoff
is a constant common to every profile. -/
theorem subgame_isNash_iff [DecidableEq ι] (N : ℕ) (h : History A) (σ : Profile A) :
    (subgame G N h).IsNash σ ↔
      ∀ (i : ι) (τ : Strategy A i),
        contPayoff G (Function.update σ i τ) i (N - h.length) h ≤
          contPayoff G σ i (N - h.length) h := by
  rw [StrategicGame.isNash_iff_update_le]
  simp only [subgame, add_le_add_iff_left]

/-- **The last-round residual game.** After any history `h` with exactly one round left, the
payoff of the subgame is the realized past payoff of `h` plus the stage payoff of the current
stage profile. -/
theorem subgame_payoff_of_length_succ {N : ℕ} {h : History A} (hN : h.length + 1 = N)
    (σ : Profile A) (i : ι) :
    (subgame G N h).payoff i σ = pastPayoff G i h + G.payoff i (play σ h) := by
  have hr : N - h.length = 0 + 1 := by omega
  simp only [subgame, hr, contPayoff_succ, contPayoff_zero, add_zero]

/-- **Last round, arbitrary history.** With exactly one round left after `h`, a profile is a Nash
equilibrium of the subgame after `h` exactly when the stage profile it plays there is a Nash
equilibrium of the stage game. -/
theorem subgame_isNash_iff_of_length_succ [DecidableEq ι] {N : ℕ} {h : History A}
    (hN : h.length + 1 = N) (σ : Profile A) :
    (subgame G N h).IsNash σ ↔ G.IsNash (play σ h) := by
  have hr : N - h.length = 0 + 1 := by omega
  rw [subgame_isNash_iff, hr, StrategicGame.isNash_iff_update_le]
  simp only [contPayoff_succ, contPayoff_zero, add_zero, play_update]
  constructor
  · intro H i b
    exact H i fun _ => b
  · intro H i τ
    exact H i (τ h)

/-- **Zero horizon.** With no rounds there is no decision: every profile is subgame perfect. -/
theorem isSubgamePerfect_zero [DecidableEq ι] (σ : Profile A) : IsSubgamePerfect G 0 σ := by
  intro h _
  rw [subgame_isNash_iff]
  intro i τ
  simp

/-- A subgame-perfect equilibrium is a Nash equilibrium of the whole repeated game. -/
theorem IsSubgamePerfect.isNash [DecidableEq ι] {N : ℕ} {σ : Profile A}
    (hσ : IsSubgamePerfect G N σ) : (subgame G N []).IsNash σ :=
  hσ [] (Nat.zero_le N)

/-- **The one-shot deviation principle for finite repetitions.** A profile is subgame perfect
exactly when, at every nonterminal history `h`, no player gains by changing only the current
action and then following the profile in the remaining `N - h.length - 1` rounds. -/
theorem isSubgamePerfect_iff_oneShot [DecidableEq ι] (N : ℕ) (σ : Profile A) :
    IsSubgamePerfect G N σ ↔
      ∀ h : History A, h.length < N → ∀ (i : ι) (b : A i),
        G.payoff i (Function.update (play σ h) i b) +
            contPayoff G σ i (N - h.length - 1) (Function.update (play σ h) i b :: h) ≤
          G.payoff i (play σ h) + contPayoff G σ i (N - h.length - 1) (play σ h :: h) := by
  classical
  constructor
  · intro hσ h hlen i b
    have H := (subgame_isNash_iff N h σ).1 (hσ h hlen.le) i
      (fun h' => if h' = h then b else σ i h')
    have hr : N - h.length = (N - h.length - 1) + 1 := by omega
    have hb : (if h = h then b else σ i h) = b := by simp
    rw [hr, contPayoff_succ, contPayoff_succ, play_update, hb] at H
    rwa [contPayoff_congr (σ' := σ) i _ _ ?_] at H
    intro h' hh'
    simp only [List.length_cons] at hh'
    have hne : h' ≠ h := by
      rintro rfl
      omega
    rw [play_update]
    simp only [hne, ↓reduceIte]
    exact Function.update_eq_self i (play σ h')
  · intro hos
    have claim : ∀ (r : ℕ) (h : History A), h.length + r = N →
        ∀ (i : ι) (τ : Strategy A i),
          contPayoff G (Function.update σ i τ) i r h ≤ contPayoff G σ i r h := by
      intro r
      induction r with
      | zero => intro h _ i τ; simp
      | succ r ih =>
        intro h hlen i τ
        rw [contPayoff_succ, contPayoff_succ, play_update]
        have h1 := ih (Function.update (play σ h) i (τ h) :: h) (by simp; omega) i τ
        have h2 := hos h (by omega) i (τ h)
        have hr : N - h.length - 1 = r := by omega
        rw [hr] at h2
        linarith
    intro h hlen
    rw [subgame_isNash_iff]
    intro i τ
    exact claim (N - h.length) h (by omega) i τ

/-- Fix a pure stage Nash equilibrium `a`. Any profile that plays this same `a` after every
nonterminal history of the `N`-round game is subgame perfect. -/
theorem isSubgamePerfect_of_play_eq [DecidableEq ι] {a : ∀ j, A j} (ha : G.IsNash a) (N : ℕ)
    {σ : Profile A} (hσ : ∀ h : History A, h.length < N → play σ h = a) :
    IsSubgamePerfect G N σ := by
  rw [isSubgamePerfect_iff_oneShot]
  intro h hlen i b
  have hval : ∀ c : ∀ j, A j,
      contPayoff G σ i (N - h.length - 1) (c :: h) = (N - h.length - 1 : ℕ) * G.payoff i a := by
    intro c
    apply contPayoff_eq_of_play_eq
    intro h' h1 h2
    simp only [List.length_cons] at h1 h2
    exact hσ h' (by omega)
  rw [hval, hval, hσ h hlen]
  have hb := (StrategicGame.isNash_iff_update_le G a).1 ha i b
  linarith

/-- **Existence.** If the stage game has a pure Nash equilibrium, then for every horizon `N`
the repeated game has a subgame-perfect equilibrium: play that stage equilibrium after every
history. -/
theorem exists_isSubgamePerfect [DecidableEq ι] {a : ∀ j, A j} (ha : G.IsNash a) (N : ℕ) :
    ∃ σ : Profile A, IsSubgamePerfect G N σ :=
  ⟨fun i _ => a i, isSubgamePerfect_of_play_eq ha N fun _ _ => rfl⟩

/-- **Unique stage equilibrium.** If `a` is the unique pure Nash equilibrium of the stage game,
then, for every horizon `N`, a pure profile is subgame perfect exactly when it plays `a` after every
nonterminal history. The forward direction is backward induction on the number of rounds left. This
is a pure-strategy analogue of Theorem 12.1 of the MIT 14.12 notes. -/
theorem isSubgamePerfect_iff_play_eq_of_unique [DecidableEq ι] {a : ∀ j, A j} (ha : G.IsNash a)
    (huniq : ∀ b : ∀ j, A j, G.IsNash b → b = a) (N : ℕ) (σ : Profile A) :
    IsSubgamePerfect G N σ ↔ ∀ h : History A, h.length < N → play σ h = a := by
  refine ⟨fun hσ => ?_, isSubgamePerfect_of_play_eq ha N⟩
  have hos := (isSubgamePerfect_iff_oneShot N σ).1 hσ
  have claim : ∀ r : ℕ, ∀ h : History A, N - r ≤ h.length → h.length < N → play σ h = a := by
    intro r
    induction r with
    | zero => intro h h1 h2; omega
    | succ r ih =>
      intro h h1 h2
      by_cases hh : N - r ≤ h.length
      · exact ih h hh h2
      · apply huniq
        rw [StrategicGame.isNash_iff_update_le]
        intro i b
        have hval : ∀ c : ∀ j, A j,
            contPayoff G σ i (N - h.length - 1) (c :: h) =
              (N - h.length - 1 : ℕ) * G.payoff i a := by
          intro c
          apply contPayoff_eq_of_play_eq
          intro h' h1' h2'
          simp only [List.length_cons] at h1' h2'
          exact ih h' (by omega) (by omega)
        have H := hos h h2 i b
        rw [hval, hval] at H
        linarith
  intro h hlen
  exact claim N h (by omega) hlen

end MathlibExt.GameTheory.FiniteRepetition
