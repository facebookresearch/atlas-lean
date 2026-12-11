/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Games.StochasticParity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for turn-based stochastic parity games

A Nature state leads deterministically to a player state. From there a play can end at a
terminal state with reward `1/2`, or visit an infinite loop. Alternating priorities `2` and
`1` gives payoff `1` under max-parity; staying at priority `1` gives payoff `0`.
-/

set_option autoImplicit false

namespace CSLibExtTest.Computability.Games.StochasticParity

open Cslib Cslib.Games Set Filter MeasureTheory

private def edge (s t : Fin 4) : Prop :=
  (s = 0 ∧ t = 1) ∨ (s = 1 ∧ (t = 2 ∨ t = 3)) ∨ (s = 3 ∧ (t = 1 ∨ t = 3))

private def owner (s : Fin 4) : Option Player :=
  if s = 0 then none else if s = 1 then some .even else some .odd

private noncomputable def arena : StochasticArena (Fin 4) where
  edge := edge
  owner := owner
  chance := fun _ _ => PMF.pure 1
  support_chance := by
    intro s hs
    have h0 : s = 0 := by
      by_contra h
      by_cases h1 : s = 1 <;> simp [owner, h, h1] at hs
    subst s
    ext t
    simp [edge, PMF.support_pure]

private def priority (s : Fin 4) : ℕ := if s = 1 then 2 else 1

private noncomputable def game : StochasticParityGame (Fin 4) where
  arena := arena
  parity :=
    { priority := priority
      finite_range := Set.finite_range _
      reward := fun _ => ⟨1 / 2, by norm_num⟩ }

private theorem terminal_two : arena.IsTerminal (2 : Fin 4) := by
  intro t
  norm_num [arena, edge]

example : (arena.chance 0 rfl).support = {1} := PMF.support_pure _

example : ¬ arena.IsTerminal (0 : Fin 4) := fun h => h 1 (Or.inl ⟨rfl, rfl⟩)

private noncomputable def finitePlay : arena.CompletedPath :=
  .finite 2 (![0, 1, 2] : Fin 3 → Fin 4) (by intro i; fin_cases i <;> simp [arena, edge])
    terminal_two

example : game.payoff finitePlay = 1 / 2 := rfl

example : game.payoff (.finite 0 (fun _ => 2) (fun i => Fin.elim0 i) terminal_two) = 1 / 2 := rfl

example : finitePlay.stateAt arena 3 = none := rfl

private def alternate : ωSequence (Fin 4) := ⟨fun n => if n % 2 = 0 then 1 else 3⟩

private theorem alternate_legal (n : ℕ) : arena.edge (alternate n) (alternate (n + 1)) := by
  by_cases h : n % 2 = 0
  · have h' : (n + 1) % 2 ≠ 0 := by omega
    simp [arena, edge, alternate, h, h']
  · have h' : (n + 1) % 2 = 0 := by omega
    simp [arena, edge, alternate, h, h']

private theorem alternate_even : ωSequence.ParityEven (alternate.map priority) := by
  refine (ωSequence.parityEven_iff_frequently_two (fun n => ?_)).2 ?_
  · by_cases h : n % 2 = 0 <;> simp [alternate, priority, h]
  · rw [Filter.frequently_atTop]
    intro n
    refine ⟨2 * n, by omega, ?_⟩
    have hm : 2 * n % 2 = 0 := by omega
    simp [alternate, priority, hm]

example : game.payoff (.infinite alternate alternate_legal) = 1 := by
  classical
  have h : ωSequence.ParityEven (alternate.map game.parity.priority) := alternate_even
  simp [StochasticParityGame.payoff, h]

private def stayOdd : ωSequence (Fin 4) := ωSequence.const 3

example : game.payoff (.infinite stayOdd (fun _ => Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))) = 0 := by
  classical
  have h : ¬ ωSequence.ParityEven (stayOdd.map game.parity.priority) := by
    intro hp
    have he := (ωSequence.parityEven_iff_frequently_two
      (ps := stayOdd.map game.parity.priority) (fun _ => Or.inl rfl)).1 hp
    obtain ⟨n, _, hn⟩ := Filter.frequently_atTop.mp he 0
    change 1 = 2 at hn
    omega
  simp [StochasticParityGame.payoff, h]

example : IsOpen (arena.cylinder (![0, 1] : Fin 2 → Fin 4)) := arena.isOpen_cylinder _

example : Measurable game.payoff := game.measurable_payoff

-- No countability instance is needed, even when a player can move to every state.
example : StochasticParityGame (Set ℕ) where
  arena :=
    { edge := fun _ _ => True
      owner := fun _ => some .even
      chance := fun _ h => nomatch h
      support_chance := fun _ h => nomatch h }
  parity :=
    { priority := fun _ => 0
      finite_range := by simp
      reward := fun _ => ⟨0, by simp⟩ }

end CSLibExtTest.Computability.Games.StochasticParity
