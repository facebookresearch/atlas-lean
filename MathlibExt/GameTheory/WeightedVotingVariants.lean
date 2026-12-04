/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.WeightedVotingExamples
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two more three-player weighted voting games: `[4; 2, 2, 1]` and `[3; 3, 1, 1]`

Players `A = 0`, `B = 1`, `C = 2`, both games built with `weightedGame` from their weights and
quota. Both games are worked examples constructed here; the references supply the definitions.

* `[4; 2, 2, 1]` (`smallVoterGame`): only `AB` and `ABC` win. Player `C` has weight `1` but no
  swing, since the coalitions without `C` weigh `0`, `2` or `4` and none lies in `[3, 4)`. So `C`
  is a null player and has power `0` (`shapleyFormula_smallVoterGame_two`), and the power vector is
  `(1/2, 1/2, 0)`. A positive weight does not give positive power
  (`exists_pos_weight_shapleyFormula_eq_zero`).
* `[3; 3, 1, 1]` (`dictatorGame`): raising `A`'s weight in `vetoGame`, the game `[3; 2, 1, 1]`,
  to `3` makes `A` a dictator: a coalition wins exactly when it contains `A`. Now `B` and `C` are
  null players, the power vector is `(1, 0, 0)`, the core is still the single allocation
  `(1, 0, 0)`, and, unlike in `[3; 2, 1, 1]`, the Shapley allocation lies in it.

The file also records that a nonempty core need not contain the Shapley value: the core of
`[3; 2, 1, 1]` is nonempty and does not contain the Shapley value
(`exists_isCoreAllocation_and_not_isCoreAllocation_shapleyFormula`).

## References

* Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press (1994),
  Exercise 261.1, Exercise 289.2 and Definition 291.2.
* L. S. Shapley and M. Shubik, "A Method for Evaluating the Distribution of Power in a Committee
  System", *American Political Science Review* 48 (1954), 787–792.
-/

@[expose] public section

namespace MathlibExt.GameTheory.WeightedVotingVariants

open Finset
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.BondarevaShapleyWanted
open MathlibExt.GameTheory.SimpleGame
open MathlibExt.GameTheory.WeightedVoting
open MathlibExt.GameTheory.WeightedVotingExamples

/-! ### `[4; 2, 2, 1]` -/

/-- **The weighted voting game `[4; 2, 2, 1]`.** Players `A = 0` and `B = 1` have weight `2`,
player `C = 2` weight `1`, and the quota is `4`. -/
noncomputable def smallVoterGame : CoopGame (Fin 3) :=
  weightedGame ![2, 2, 1] 4 (by norm_num)

/-- **Worth of every coalition in `[4; 2, 2, 1]`.** A coalition wins exactly when it contains
both `A` and `B`. -/
theorem smallVoterGame_charFun (S : Finset (Fin 3)) :
    smallVoterGame.charFun ↑S = if 0 ∈ S ∧ 1 ∈ S then 1 else 0 := by
  have key : ∀ S : Finset (Fin 3),
      4 ≤ ∑ i ∈ S, (![2, 2, 1] : Fin 3 → ℕ) i ↔ 0 ∈ S ∧ 1 ∈ S := by decide
  rw [smallVoterGame, weightedGame_charFun_coe]
  exact if_congr (key S) rfl rfl

theorem isSimple_smallVoterGame : IsSimple smallVoterGame := by
  rw [smallVoterGame]
  exact isSimple_weightedGame_iff.2 (by decide)

/-- **`C` has no swing in `[4; 2, 2, 1]`**: no coalition `S` without `C` has
`w(S) < 4 ≤ w(S) + 1`. -/
theorem not_exists_swing_smallVoterGame_two :
    ¬ ∃ S : Finset (Fin 3), 2 ∉ S ∧ ∑ j ∈ S, (![2, 2, 1] : Fin 3 → ℕ) j < 4 ∧
      4 ≤ ∑ j ∈ S, (![2, 2, 1] : Fin 3 → ℕ) j + (![2, 2, 1] : Fin 3 → ℕ) 2 := by
  decide

/-- **`C` has power `0` in `[4; 2, 2, 1]`** although its weight is `1`. Power is nonnegative in a
weighted voting game, and it is not positive because `C` has no swing. -/
theorem shapleyFormula_smallVoterGame_two : shapleyFormula smallVoterGame 2 = 0 := by
  have hpos : ¬ 0 < shapleyFormula smallVoterGame 2 := by
    rw [smallVoterGame, shapleyFormula_weightedGame_pos_iff_exists_coalition]
    exact not_exists_swing_smallVoterGame_two
  exact le_antisymm (not_lt.mp hpos)
    (shapleyFormula_nonneg isZeroOne_weightedGame monotone_weightedGame 2)

/-- **`C` is a null player in `[4; 2, 2, 1]`**: adding `C` never changes a coalition's worth, even
though `C`'s weight is positive. -/
theorem isNullPlayer_smallVoterGame_two : IsNullPlayer smallVoterGame 2 := by
  intro S _
  obtain ⟨T, rfl⟩ := S.toFinite.exists_finset_coe
  rw [← coe_insert, smallVoterGame_charFun, smallVoterGame_charFun]
  have key : ∀ T : Finset (Fin 3), (0 ∈ insert 2 T ∧ 1 ∈ insert 2 T ↔ 0 ∈ T ∧ 1 ∈ T) := by
    decide
  exact if_congr (key T) rfl rfl

/-- **Shapley–Shubik power in `[4; 2, 2, 1]` is `(1/2, 1/2, 0)`.** In each order the pivot is
whichever of `A` and `B` arrives second: `A` in three orders, `B` in the other three, `C` in
none. -/
theorem shapleyFormula_smallVoterGame : shapleyFormula smallVoterGame = ![1 / 2, 1 / 2, 0] := by
  have hcount : ∀ i : Fin 3,
      ((univ : Finset (Fin (Fintype.card (Fin 3)) ≃ Fin 3)).filter fun e =>
          ∑ j ∈ predecessors e i, (![2, 2, 1] : Fin 3 → ℕ) j < 4 ∧
            4 ≤ ∑ j ∈ predecessors e i, (![2, 2, 1] : Fin 3 → ℕ) j +
              (![2, 2, 1] : Fin 3 → ℕ) i).card = ![3, 3, 0] i := by
    decide
  funext i
  rw [smallVoterGame, shapleyFormula_weightedGame, hcount, Fintype.card_fin]
  fin_cases i <;> norm_num [Nat.factorial]

/-- **A positive weight can carry no power**: some weighted voting game gives a player of positive
weight Shapley–Shubik power `0`. -/
theorem exists_pos_weight_shapleyFormula_eq_zero :
    ∃ (w : Fin 3 → ℕ) (q : ℕ) (hq : 0 < q) (i : Fin 3),
      0 < w i ∧ shapleyFormula (weightedGame w q hq) i = 0 :=
  ⟨![2, 2, 1], 4, by norm_num, 2, by decide, shapleyFormula_smallVoterGame_two⟩

/-! ### `[3; 3, 1, 1]` -/

/-- **The weighted voting game `[3; 3, 1, 1]`**: the game `[3; 2, 1, 1]` (`vetoGame`) with `A`'s
weight raised to `3`. -/
noncomputable def dictatorGame : CoopGame (Fin 3) :=
  weightedGame ![3, 1, 1] 3 (by norm_num)

/-- **Worth of every coalition in `[3; 3, 1, 1]`.** A coalition wins exactly when it contains `A`;
in particular `BC` still loses. -/
theorem dictatorGame_charFun (S : Finset (Fin 3)) :
    dictatorGame.charFun ↑S = if 0 ∈ S then 1 else 0 := by
  have key : ∀ S : Finset (Fin 3), 3 ≤ ∑ i ∈ S, (![3, 1, 1] : Fin 3 → ℕ) i ↔ 0 ∈ S := by decide
  rw [dictatorGame, weightedGame_charFun_coe]
  exact if_congr (key S) rfl rfl

/-- **`A` is a dictator in `[3; 3, 1, 1]`**: a coalition wins exactly when it contains `A`. -/
theorem isWinning_dictatorGame_iff (S : Finset (Fin 3)) :
    IsWinning dictatorGame ↑S ↔ 0 ∈ S := by
  rw [IsWinning, dictatorGame_charFun]
  split_ifs with h <;> simp [h]

theorem isSimple_dictatorGame : IsSimple dictatorGame := by
  rw [dictatorGame]
  exact isSimple_weightedGame_iff.2 (by decide)

/-- **`B` and `C` are null players in `[3; 3, 1, 1]`**, although each has weight `1`. -/
theorem isNullPlayer_dictatorGame {i : Fin 3} (hi : i ≠ 0) : IsNullPlayer dictatorGame i := by
  intro S _
  obtain ⟨T, rfl⟩ := S.toFinite.exists_finset_coe
  rw [← coe_insert, dictatorGame_charFun, dictatorGame_charFun]
  have key : ∀ i : Fin 3, i ≠ 0 → ∀ T : Finset (Fin 3), (0 ∈ insert i T ↔ 0 ∈ T) := by decide
  exact if_congr (key i hi T) rfl rfl

/-- **Shapley–Shubik power in `[3; 3, 1, 1]` is `(1, 0, 0)`**: `A` is pivotal in all six orders. -/
theorem shapleyFormula_dictatorGame : shapleyFormula dictatorGame = ![1, 0, 0] := by
  have hcount : ∀ i : Fin 3,
      ((univ : Finset (Fin (Fintype.card (Fin 3)) ≃ Fin 3)).filter fun e =>
          ∑ j ∈ predecessors e i, (![3, 1, 1] : Fin 3 → ℕ) j < 3 ∧
            3 ≤ ∑ j ∈ predecessors e i, (![3, 1, 1] : Fin 3 → ℕ) j +
              (![3, 1, 1] : Fin 3 → ℕ) i).card = ![6, 0, 0] i := by
    decide
  funext i
  rw [dictatorGame, shapleyFormula_weightedGame, hcount, Fintype.card_fin]
  fin_cases i <;> norm_num [Nat.factorial]

/-- **Veto players of `[3; 3, 1, 1]`.** Only `A` has a veto. -/
theorem isVeto_dictatorGame_iff (i : Fin 3) : IsVeto dictatorGame i ↔ i = 0 := by
  rw [dictatorGame, isVeto_weightedGame_iff]
  revert i
  decide

/-- **The core of `[3; 3, 1, 1]` is the single allocation `(1, 0, 0)`.** -/
theorem isCoreAllocation_dictatorGame_iff (x : Fin 3 → ℝ) :
    IsCoreAllocation dictatorGame x ↔ x = ![1, 0, 0] := by
  rw [isCoreAllocation_iff_veto isSimple_dictatorGame]
  simp only [isVeto_dictatorGame_iff, Fin.sum_univ_three]
  constructor
  · rintro ⟨-, hsum, hz⟩
    have h1 := hz 1 (by decide)
    have h2 := hz 2 (by decide)
    funext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    refine ⟨fun i => ?_, by norm_num, fun i hi => ?_⟩
    · fin_cases i <;> simp
    · fin_cases i <;> simp_all

/-- **In `[3; 3, 1, 1]` the Shapley allocation is the core allocation**, unlike in `[3; 2, 1, 1]`
(`not_isCoreAllocation_shapleyFormula_vetoGame`). -/
theorem isCoreAllocation_shapleyFormula_dictatorGame :
    IsCoreAllocation dictatorGame (shapleyFormula dictatorGame) :=
  (isCoreAllocation_dictatorGame_iff _).2 shapleyFormula_dictatorGame

/-! ### A nonempty core without the Shapley value -/

/-- **A nonempty core need not contain the Shapley value**: `[3; 2, 1, 1]` has the core allocation
`(1, 0, 0)`, and its Shapley allocation is not a core allocation. -/
theorem exists_isCoreAllocation_and_not_isCoreAllocation_shapleyFormula :
    ∃ v : CoopGame (Fin 3),
      (∃ x, IsCoreAllocation v x) ∧ ¬ IsCoreAllocation v (shapleyFormula v) :=
  ⟨vetoGame, ⟨_, (isCoreAllocation_vetoGame_iff _).2 rfl⟩,
    not_isCoreAllocation_shapleyFormula_vetoGame⟩

end MathlibExt.GameTheory.WeightedVotingVariants
