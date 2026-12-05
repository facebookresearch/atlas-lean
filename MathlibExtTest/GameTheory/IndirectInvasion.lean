/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.IndirectInvasion
import Mathlib.Tactic.NormNum

/-! # Tests for `MathlibExt.GameTheory.IndirectInvasion`

The notions are not vacuous, on a game with three strategies whose payoffs are those of
tit-for-tat (`tft`), always-cooperate (`allC`) and always-defect (`allD`) in the repeated
prisoner's dilemma with `T, R, P, S = 5, 3, 1, 0` and continuation probability `3 / 4`,
normalized by `1 - 3 / 4`:

* `allC` is a neutral mutant of `tft`, `allD` is unable to invade `tft`, and `allD` can invade
  `allC`; each excludes the other two relations;
* so `tft` is neutrally stable and a Nash equilibrium, but it is neither evolutionarily stable nor
  robust against indirect invasions, the chain `tft`, `allC` leading to an invasion by `allD`;
* `allD` is evolutionarily stable, and so robust against indirect invasions;
* `allC` is not neutrally stable. -/

namespace MathlibExtTest.GameTheory.IndirectInvasion

open MathlibExt.GameTheory MathlibExt.GameTheory.EvolutionaryGame

/-- Tit-for-tat, always-cooperate and always-defect. -/
inductive Three
  | tft
  | allC
  | allD
  deriving DecidableEq

instance : Nonempty Three :=
  ⟨.tft⟩

/-- The normalized payoffs of tit-for-tat, always-cooperate and always-defect against each other,
with `T, R, P, S = 5, 3, 1, 0` and continuation probability `3 / 4`. -/
noncomputable def threePayoff : Three → Three → ℝ
  | .tft, .tft => 3
  | .tft, .allC => 3
  | .tft, .allD => 3 / 4
  | .allC, .tft => 3
  | .allC, .allC => 3
  | .allC, .allD => 0
  | .allD, .tft => 2
  | .allD, .allC => 5
  | .allD, .allD => 1

theorem neutral_tft_allC : IsNeutralMutant threePayoff .tft .allC := by
  norm_num [IsNeutralMutant, threePayoff]

theorem unable_tft_allD : UnableToInvade threePayoff .tft .allD := by
  norm_num [UnableToInvade, threePayoff]

theorem invade_allC_allD : CanInvade threePayoff .allC .allD := by
  norm_num [CanInvade, threePayoff]

example : ¬ CanInvade threePayoff .tft .allC :=
  neutral_tft_allC.not_canInvade

example : ¬ IsNeutralMutant threePayoff .tft .allD :=
  unable_tft_allD.not_isNeutralMutant

example : ¬ CanInvade threePayoff .tft .allD :=
  unable_tft_allD.not_canInvade

example : ¬ UnableToInvade threePayoff .allC .allD := by
  norm_num [UnableToInvade, threePayoff]

/- The second player of `symmetricGame` receives the payoff of its own strategy against the first
player's. -/
example : (symmetricGame threePayoff).payoff 1 (fun i => if i = 0 then .allD else .tft) =
    threePayoff .tft .allD := by
  simp [symmetricGame]

theorem tft_isNeutrallyStable : IsNeutrallyStable threePayoff .tft := by
  intro t
  cases t <;> norm_num [UnableToInvade, IsNeutralMutant, threePayoff]

example : (symmetricGame threePayoff).IsNash fun _ => .tft :=
  tft_isNeutrallyStable.isNash

example : (symmetricGame threePayoff).IsNash fun _ => .tft := by
  rw [symmetricGame_isNash_iff]
  intro t
  cases t <;> norm_num [threePayoff]

example : ¬ IsEvolutionarilyStable threePayoff .tft :=
  not_isEvolutionarilyStable_of_isNeutralMutant neutral_tft_allC (by decide)

example : ¬ IsRobustAgainstIndirectInvasions threePayoff .tft :=
  not_isRobustAgainstIndirectInvasions_of_isNeutralMutant neutral_tft_allC invade_allC_allD

theorem allD_isEvolutionarilyStable : IsEvolutionarilyStable threePayoff .allD := by
  intro t ht
  cases t
  · left
    norm_num [threePayoff]
  · left
    norm_num [threePayoff]
  · exact absurd rfl ht

example : IsRobustAgainstIndirectInvasions threePayoff .allD :=
  allD_isEvolutionarilyStable.isRobustAgainstIndirectInvasions

example : ¬ IsNeutrallyStable threePayoff .allC := fun h =>
  isNeutrallyStable_iff_forall_not_canInvade.1 h .allD invade_allC_allD

end MathlibExtTest.GameTheory.IndirectInvasion
