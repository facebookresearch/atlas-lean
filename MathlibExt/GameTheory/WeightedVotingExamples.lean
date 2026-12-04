/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.WeightedVoting
public import MathlibExt.GameTheory.ApproximateCore
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Two three-player weighted voting games

Worked computations for the weighted voting games `[3; 2, 1, 1]` and `[2; 1, 1, 1]` on the
players `A = 0`, `B = 1`, `C = 2`, both built with `weightedGame` from their weights and quota.

* `[3; 2, 1, 1]` (`vetoGame`): the winning coalitions are `AB`, `AC` and `ABC`, so `BC` loses.
  Listing the six orders `ABC, ACB, BAC, BCA, CAB, CBA`, the pivotal players are
  `B, C, A, A, A, A`, so the Shapley–Shubik power is `(2/3, 1/6, 1/6)`. Player `A` is the only
  veto player, so the core is the single allocation `(1, 0, 0)`; the Shapley allocation is not in
  it, since the winning coalition `AB` (or `AC`) receives only `5/6` there.
* `[2; 1, 1, 1]` (`majorityGame`): the winning coalitions are the three pairs and `ABC`. The
  weights `1/2` on each pair are balanced and give the pairs a weighted worth `3/2 > 1`, so the
  game is not balanced and, by the Bondareva–Shapley theorem, its core is empty. Nobody has a
  veto, which gives the same conclusion through `exists_isCoreAllocation_iff`. Each player has
  power `1/3`.

## References

* Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press (1994),
  Exercise 261.1 and Definition 291.2.
* L. S. Shapley and M. Shubik, "A Method for Evaluating the Distribution of Power in a Committee
  System", *American Political Science Review* 48 (1954), 787–792.
-/

namespace MathlibExt.GameTheory.WeightedVotingExamples

open Finset
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.BondarevaShapleyWanted
open MathlibExt.GameTheory.ApproximateCore
open MathlibExt.GameTheory.SimpleGame
open MathlibExt.GameTheory.WeightedVoting

/-! ### Orders of three players -/

/-- Orders of the three players, as used by `predecessors` and the random-order formula: an order
maps each position to the player in it. -/
abbrev Order3 : Type := Fin (Fintype.card (Fin 3)) ≃ Fin 3

/-- The order whose positions `0, 1, 2` hold the players `σ 0, σ 1, σ 2`. -/
def ofPerm (σ : Equiv.Perm (Fin 3)) : Order3 :=
  (finCongr (Fintype.card_fin 3)).trans σ

/-- The order `A, B, C`. -/
def orderABC : Order3 := ofPerm (Equiv.refl _)

/-- The order `A, C, B`. -/
def orderACB : Order3 := ofPerm (Equiv.swap 1 2)

/-- The order `B, A, C`. -/
def orderBAC : Order3 := ofPerm (Equiv.swap 0 1)

/-- The order `B, C, A`. -/
def orderBCA : Order3 := ofPerm ((Equiv.swap 1 2).trans (Equiv.swap 0 1))

/-- The order `C, A, B`. -/
def orderCAB : Order3 := ofPerm ((Equiv.swap 0 1).trans (Equiv.swap 1 2))

/-- The order `C, B, A`. -/
def orderCBA : Order3 := ofPerm (Equiv.swap 0 2)

/-- The six orders listed above place the players as their names say. -/
theorem orders_spec :
    (orderABC 0, orderABC 1, orderABC 2) = (0, 1, 2) ∧
    (orderACB 0, orderACB 1, orderACB 2) = (0, 2, 1) ∧
    (orderBAC 0, orderBAC 1, orderBAC 2) = (1, 0, 2) ∧
    (orderBCA 0, orderBCA 1, orderBCA 2) = (1, 2, 0) ∧
    (orderCAB 0, orderCAB 1, orderCAB 2) = (2, 0, 1) ∧
    (orderCBA 0, orderCBA 1, orderCBA 2) = (2, 1, 0) := by
  decide

/-- **The six orders are all the orders of three players.** -/
theorem univ_order3 :
    (univ : Finset Order3) =
      {orderABC, orderACB, orderBAC, orderBCA, orderCAB, orderCBA} := by
  refine (eq_of_subset_of_card_le (subset_univ _) ?_).symm
  rw [card_univ, Fintype.card_equiv orderABC]
  decide

/-! ### The game `[3; 2, 1, 1]` -/

/-- **The weighted voting game `[3; 2, 1, 1]`.** Player `A = 0` has weight `2`, players `B = 1`
and `C = 2` weight `1`, and the quota is `3`. -/
noncomputable def vetoGame : CoopGame (Fin 3) :=
  weightedGame ![2, 1, 1] 3 (by norm_num)

/-- **Worth of every coalition in `[3; 2, 1, 1]`.** A coalition wins exactly when it contains `A`
and one of `B` and `C`. -/
theorem vetoGame_charFun (S : Finset (Fin 3)) :
    vetoGame.charFun ↑S = if 0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S) then 1 else 0 := by
  have key : ∀ S : Finset (Fin 3),
      3 ≤ ∑ i ∈ S, (![2, 1, 1] : Fin 3 → ℕ) i ↔ 0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S) := by decide
  rw [vetoGame, weightedGame_charFun_coe]
  exact if_congr (key S) rfl rfl

/-- The coalition `BC` loses. -/
theorem vetoGame_charFun_BC : vetoGame.charFun ↑({1, 2} : Finset (Fin 3)) = 0 := by
  rw [vetoGame_charFun]
  exact ite_eq_right_iff.2 fun h => absurd h (by decide)

/-- The coalition `AB` wins. -/
theorem vetoGame_charFun_AB : vetoGame.charFun ↑({0, 1} : Finset (Fin 3)) = 1 := by
  rw [vetoGame_charFun]
  exact ite_eq_left_iff.2 fun h => (h (by decide)).elim

/-- The coalition `AC` wins. -/
theorem vetoGame_charFun_AC : vetoGame.charFun ↑({0, 2} : Finset (Fin 3)) = 1 := by
  rw [vetoGame_charFun]
  exact ite_eq_left_iff.2 fun h => (h (by decide)).elim

theorem isSimple_vetoGame : IsSimple vetoGame := by
  rw [vetoGame]
  exact isSimple_weightedGame_iff.2 (by decide)

/-- Pivots in `[3; 2, 1, 1]`, from the weights: player `i` is pivotal in the order `e` exactly
when its predecessors weigh less than `3` and reach `3` with `i`. -/
theorem isPivotal_vetoGame_iff (e : Order3) (i : Fin 3) :
    IsPivotal vetoGame ↑(predecessors e i) i ↔
      ∑ j ∈ predecessors e i, (![2, 1, 1] : Fin 3 → ℕ) j < 3 ∧
        3 ≤ ∑ j ∈ predecessors e i, (![2, 1, 1] : Fin 3 → ℕ) j + (![2, 1, 1] : Fin 3 → ℕ) i :=
  isPivotal_weightedGame_coe_iff_of_notMem (notMem_predecessors_self e i)

/-- In the order `ABC` the pivot is `B`. -/
theorem pivot_orderABC (i : Fin 3) :
    IsPivotal vetoGame ↑(predecessors orderABC i) i ↔ i = 1 := by
  rw [isPivotal_vetoGame_iff]
  revert i
  decide

/-- In the order `ACB` the pivot is `C`. -/
theorem pivot_orderACB (i : Fin 3) :
    IsPivotal vetoGame ↑(predecessors orderACB i) i ↔ i = 2 := by
  rw [isPivotal_vetoGame_iff]
  revert i
  decide

/-- In the order `BAC` the pivot is `A`. -/
theorem pivot_orderBAC (i : Fin 3) :
    IsPivotal vetoGame ↑(predecessors orderBAC i) i ↔ i = 0 := by
  rw [isPivotal_vetoGame_iff]
  revert i
  decide

/-- In the order `BCA` the pivot is `A`. -/
theorem pivot_orderBCA (i : Fin 3) :
    IsPivotal vetoGame ↑(predecessors orderBCA i) i ↔ i = 0 := by
  rw [isPivotal_vetoGame_iff]
  revert i
  decide

/-- In the order `CAB` the pivot is `A`. -/
theorem pivot_orderCAB (i : Fin 3) :
    IsPivotal vetoGame ↑(predecessors orderCAB i) i ↔ i = 0 := by
  rw [isPivotal_vetoGame_iff]
  revert i
  decide

/-- In the order `CBA` the pivot is `A`. -/
theorem pivot_orderCBA (i : Fin 3) :
    IsPivotal vetoGame ↑(predecessors orderCBA i) i ↔ i = 0 := by
  rw [isPivotal_vetoGame_iff]
  revert i
  decide

/-- **Shapley–Shubik power in `[3; 2, 1, 1]` is `(2/3, 1/6, 1/6)`.** Player `A` is pivotal in
four of the six orders, `B` and `C` in one each. -/
theorem shapleyFormula_vetoGame : shapleyFormula vetoGame = ![2 / 3, 1 / 6, 1 / 6] := by
  have hcount : ∀ i : Fin 3,
      ((univ : Finset Order3).filter fun e =>
          ∑ j ∈ predecessors e i, (![2, 1, 1] : Fin 3 → ℕ) j < 3 ∧
            3 ≤ ∑ j ∈ predecessors e i, (![2, 1, 1] : Fin 3 → ℕ) j +
              (![2, 1, 1] : Fin 3 → ℕ) i).card = ![4, 1, 1] i := by
    rw [univ_order3]
    decide
  funext i
  rw [vetoGame, shapleyFormula_weightedGame, hcount, Fintype.card_fin]
  fin_cases i <;> norm_num [Nat.factorial]

/-- **Veto players of `[3; 2, 1, 1]`.** Only `A` has a veto: `B` and `C` together weigh `2 < 3`,
while `A` with either of them reaches the quota. -/
theorem isVeto_vetoGame_iff (i : Fin 3) : IsVeto vetoGame i ↔ i = 0 := by
  rw [vetoGame, isVeto_weightedGame_iff]
  revert i
  decide

/-- **The core of `[3; 2, 1, 1]` is the single allocation `(1, 0, 0)`.** -/
theorem isCoreAllocation_vetoGame_iff (x : Fin 3 → ℝ) :
    IsCoreAllocation vetoGame x ↔ x = ![1, 0, 0] := by
  rw [isCoreAllocation_iff_veto isSimple_vetoGame]
  simp only [isVeto_vetoGame_iff, Fin.sum_univ_three]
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

/-- **The coalition `AB` rejects the Shapley allocation of `[3; 2, 1, 1]`.** It wins, but the
Shapley value pays it only `2/3 + 1/6 = 5/6`. -/
theorem shapleyFormula_vetoGame_rejected_AB :
    ∑ i ∈ ({0, 1} : Finset (Fin 3)), shapleyFormula vetoGame i <
      vetoGame.charFun ↑({0, 1} : Finset (Fin 3)) := by
  rw [vetoGame_charFun_AB, shapleyFormula_vetoGame]
  norm_num

/-- **The coalition `AC` rejects the Shapley allocation of `[3; 2, 1, 1]`.** -/
theorem shapleyFormula_vetoGame_rejected_AC :
    ∑ i ∈ ({0, 2} : Finset (Fin 3)), shapleyFormula vetoGame i <
      vetoGame.charFun ↑({0, 2} : Finset (Fin 3)) := by
  rw [vetoGame_charFun_AC, shapleyFormula_vetoGame]
  norm_num

/-- **The Shapley allocation of `[3; 2, 1, 1]` is not in its core.** -/
theorem not_isCoreAllocation_shapleyFormula_vetoGame :
    ¬ IsCoreAllocation vetoGame (shapleyFormula vetoGame) :=
  fun h => absurd (h.2 {0, 1}) (not_le.mpr shapleyFormula_vetoGame_rejected_AB)

/-! ### The game `[2; 1, 1, 1]` -/

/-- **The weighted voting game `[2; 1, 1, 1]`.** Three players of weight `1` and quota `2`. -/
noncomputable def majorityGame : CoopGame (Fin 3) :=
  weightedGame ![1, 1, 1] 2 (by norm_num)

/-- **Worth of every coalition in `[2; 1, 1, 1]`.** A coalition wins exactly when it has at least
two members. -/
theorem majorityGame_charFun (S : Finset (Fin 3)) :
    majorityGame.charFun ↑S = if 2 ≤ S.card then 1 else 0 := by
  have key : ∀ S : Finset (Fin 3),
      2 ≤ ∑ i ∈ S, (![1, 1, 1] : Fin 3 → ℕ) i ↔ 2 ≤ S.card := by decide
  rw [majorityGame, weightedGame_charFun_coe]
  exact if_congr (key S) rfl rfl

/-- **All three pairs win in `[2; 1, 1, 1]`.** -/
theorem majorityGame_charFun_pairs :
    majorityGame.charFun ↑({0, 1} : Finset (Fin 3)) = 1 ∧
      majorityGame.charFun ↑({0, 2} : Finset (Fin 3)) = 1 ∧
      majorityGame.charFun ↑({1, 2} : Finset (Fin 3)) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [majorityGame_charFun] <;>
    exact ite_eq_left_iff.2 fun h => (h (by decide)).elim

/-- **Single players lose in `[2; 1, 1, 1]`.** -/
theorem majorityGame_charFun_singleton (i : Fin 3) :
    majorityGame.charFun ↑({i} : Finset (Fin 3)) = 0 := by
  rw [majorityGame_charFun]
  simp

theorem isSimple_majorityGame : IsSimple majorityGame := by
  rw [majorityGame]
  exact isSimple_weightedGame_iff.2 (by decide)

/-- **Nobody has a veto in `[2; 1, 1, 1]`.** -/
theorem not_isVeto_majorityGame (i : Fin 3) : ¬ IsVeto majorityGame i := by
  rw [majorityGame, isVeto_weightedGame_iff]
  revert i
  decide

/-- **Half-pair weights.** Weight `1/2` on each two-player coalition of three players and `0`
elsewhere. -/
noncomputable def halfPairWeights (S : Finset (Fin 3)) : ℝ :=
  if S.card = 2 then 1 / 2 else 0

/-- **The half-pair weights are balanced**: each player lies in two pairs. -/
theorem isBalancedWeights_halfPairWeights : IsBalancedWeights halfPairWeights := by
  refine ⟨by simp [halfPairWeights], fun S => ?_, fun j => ?_⟩
  · unfold halfPairWeights
    split_ifs <;> norm_num
  · have hc : ((univ.filter (j ∈ ·)).filter fun S : Finset (Fin 3) => S.card = 2).card = 2 := by
      revert j
      decide
    unfold halfPairWeights
    rw [← sum_filter, sum_const, hc]
    norm_num

/-- **The half-pair weights give `[2; 1, 1, 1]` a weighted worth of `3/2`.** -/
theorem sum_halfPairWeights_mul_majorityGame :
    ∑ S : Finset (Fin 3), halfPairWeights S * majorityGame.charFun ↑S = 3 / 2 := by
  have hterm (S : Finset (Fin 3)) :
      halfPairWeights S * majorityGame.charFun ↑S = if S.card = 2 then 1 / 2 else 0 := by
    rw [majorityGame_charFun]
    unfold halfPairWeights
    split_ifs <;> first | omega | norm_num
  have hc : (univ.filter fun S : Finset (Fin 3) => S.card = 2).card = 3 := by decide
  rw [sum_congr rfl fun S _ => hterm S, ← sum_filter, sum_const, hc]
  norm_num

/-- **`[2; 1, 1, 1]` is not balanced**: the half-pair weights give weighted worth `3/2`, more
than the grand coalition's worth `1`. -/
theorem not_isBalanced_majorityGame : ¬ IsBalanced majorityGame := by
  rw [isBalanced_iff_forall_isBalancedWeights]
  intro h
  have := h _ isBalancedWeights_halfPairWeights
  rw [sum_halfPairWeights_mul_majorityGame, ← coe_univ, majorityGame_charFun] at this
  norm_num at this

/-- **The core of `[2; 1, 1, 1]` is empty.** The half-pair weights violate balancedness
(`not_isBalanced_majorityGame`), so the Bondareva–Shapley theorem rules out a core allocation. -/
theorem not_exists_isCoreAllocation_majorityGame :
    ¬ ∃ x, IsCoreAllocation majorityGame x :=
  fun h => not_isBalanced_majorityGame ((bondareva_shapley majorityGame).1 h)

/-- **Each player of `[2; 1, 1, 1]` has power `1/3`**: it is pivotal exactly when it arrives
second, in two of the six orders. -/
theorem shapleyFormula_majorityGame (i : Fin 3) : shapleyFormula majorityGame i = 1 / 3 := by
  have hcount : ∀ i : Fin 3,
      ((univ : Finset Order3).filter fun e =>
          ∑ j ∈ predecessors e i, (![1, 1, 1] : Fin 3 → ℕ) j < 2 ∧
            2 ≤ ∑ j ∈ predecessors e i, (![1, 1, 1] : Fin 3 → ℕ) j +
              (![1, 1, 1] : Fin 3 → ℕ) i).card = 2 := by
    rw [univ_order3]
    decide
  rw [majorityGame, shapleyFormula_weightedGame, hcount, Fintype.card_fin]
  norm_num [Nat.factorial]

end MathlibExt.GameTheory.WeightedVotingExamples
