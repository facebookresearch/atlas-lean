/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ShapleyRandomOrder
public import MathlibExt.GameTheory.BondarevaShapley
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

@[expose] public section

/-! # Simple games: veto players, the core and pivotal players

A TU game (`CoopGame`) is *simple* in the sense of Osborne and Rubinstein when every coalition is
worth `0` or `1` and the grand coalition is worth `1`; coalitions worth `1` are *winning*. The
empty coalition is worth `0` because every `CoopGame` is normalized. No monotonicity is assumed:
a coalition may lose although one of its subcoalitions wins.

A *veto player* belongs to every winning coalition. The core of a simple game consists of the
nonnegative allocations of total `1` that pay nothing to players without a veto, so it is nonempty
exactly when some player has a veto (`isCoreAllocation_iff_veto`, `exists_isCoreAllocation_iff`).

For the random-order reading of the Shapley value, a player is *pivotal* for the coalition `S` of
players arriving before it if `S` loses and `S ∪ {i}` wins. In a `0`/`1`-valued game a marginal
contribution equals `1` exactly at a pivot (`marginal_eq_one_iff`); without monotonicity it can
also equal `-1`. For monotone `0`/`1`-valued games every marginal contribution is `0` or `1`, so
the Shapley value of a player is the number of orders in which it is pivotal divided by `n!`
(`shapleyFormula_eq_card_pivotalOrders_div`), and it is positive exactly when some order makes the
player pivotal (`shapleyFormula_pos_iff`). This is the Shapley–Shubik power index.

## References

* Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press (1994),
  Exercise 261.1 (simple games, veto players and the core) and Definition 291.2 (the Shapley
  value as an average of marginal contributions over orders).
* L. S. Shapley and M. Shubik, "A Method for Evaluating the Distribution of Power in a Committee
  System", *American Political Science Review* 48 (1954), 787–792.
-/

namespace MathlibExt.GameTheory.SimpleGame

open Finset
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.BondarevaShapleyWanted

variable {Player : Type*}

/-- **Zero-one game.** Every coalition of the TU game `v` is worth `0` or `1`. -/
def IsZeroOne (v : CoopGame Player) : Prop :=
  ∀ S : Set Player, v.charFun S = 0 ∨ v.charFun S = 1

/-- **Simple game** (Osborne and Rubinstein 1994, Exercise 261.1). A TU game is simple if every
coalition is worth `0` or `1` and the grand coalition is worth `1`. Monotonicity is not part of the
definition. -/
structure IsSimple (v : CoopGame Player) : Prop where
  /-- Every coalition is worth `0` or `1`. -/
  zeroOne : IsZeroOne v
  /-- The grand coalition wins. -/
  grand : v.charFun Set.univ = 1

/-- **Winning coalition.** A coalition `S` of the TU game `v` is winning if `v(S) = 1`. -/
def IsWinning (v : CoopGame Player) (S : Set Player) : Prop :=
  v.charFun S = 1

/-- **Veto player** (Osborne and Rubinstein 1994, Exercise 261.1). Player `i` has a veto in `v` if
it belongs to every winning coalition. -/
def IsVeto (v : CoopGame Player) (i : Player) : Prop :=
  ∀ S : Set Player, IsWinning v S → i ∈ S

/-- **Pivotal player.** Player `i` is pivotal for the coalition `S` in `v` if `S` is worth `0` and
`S ∪ {i}` is worth `1`. -/
def IsPivotal (v : CoopGame Player) (S : Set Player) (i : Player) : Prop :=
  v.charFun S = 0 ∧ v.charFun (insert i S) = 1

/-- **A pivotal player does not belong to the coalition.** If `i` is pivotal for `S` in `v`, then
`i ∉ S`. -/
theorem IsPivotal.notMem {v : CoopGame Player} {S : Set Player} {i : Player}
    (h : IsPivotal v S i) : i ∉ S := by
  intro hi
  have h1 := h.2
  rw [Set.insert_eq_of_mem hi, h.1] at h1
  exact zero_ne_one h1

/-- **A marginal contribution of `1` is a pivot.** In a `0`/`1`-valued game the marginal
contribution `v(S ∪ {i}) − v(S)` equals `1` exactly when `i` is pivotal for `S`. Monotonicity is
not needed here. -/
theorem marginal_eq_one_iff {v : CoopGame Player} (hv : IsZeroOne v) (S : Set Player)
    (i : Player) : v.charFun (insert i S) - v.charFun S = 1 ↔ IsPivotal v S i := by
  unfold IsPivotal
  rcases hv S with h | h <;> rcases hv (insert i S) with h' | h' <;> rw [h, h'] <;> norm_num

/-- **Marginal contributions in a monotone zero-one game.** If `v` is `0`/`1`-valued and monotone,
then the marginal contribution `v(S ∪ {i}) − v(S)` is `1` when `i` is pivotal for `S` and `0`
otherwise. -/
theorem marginal_eq_ite {v : CoopGame Player} (hv : IsZeroOne v) (hm : Monotone v.charFun)
    (S : Set Player) (i : Player) [Decidable (IsPivotal v S i)] :
    v.charFun (insert i S) - v.charFun S = if IsPivotal v S i then 1 else 0 := by
  have hle : v.charFun S ≤ v.charFun (insert i S) := hm (Set.subset_insert i S)
  unfold IsPivotal at *
  rcases hv S with h | h <;> rcases hv (insert i S) with h' | h' <;> simp only [h, h'] at hle ⊢
  all_goals first | linarith | norm_num

section Core

variable [Fintype Player]

/-- **Core of a simple game** (Osborne and Rubinstein 1994, Exercise 261.1). An allocation is in
the core of a simple game exactly when it is nonnegative, its total is `1`, and every player
without a veto receives `0`. -/
theorem isCoreAllocation_iff_veto {v : CoopGame Player} (hs : IsSimple v) (x : Player → ℝ) :
    IsCoreAllocation v x ↔
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∀ i, ¬ IsVeto v i → x i = 0 := by
  classical
  constructor
  · rintro ⟨hsum, hS⟩
    have hnn (i : Player) : 0 ≤ x i := by
      have h := hS {i}
      rw [sum_singleton] at h
      rcases hs.zeroOne ({i} : Finset Player) with h0 | h1
      · linarith
      · linarith
    refine ⟨hnn, hsum.trans hs.grand, fun i hi => ?_⟩
    simp only [IsVeto, not_forall] at hi
    obtain ⟨S, hSw, hiS⟩ := hi
    obtain ⟨T, rfl⟩ := S.toFinite.exists_finset_coe
    have hT : 1 ≤ ∑ j ∈ T, x j := by
      have := hS T
      rwa [hSw] at this
    have hiT : i ∈ univ \ T := by simpa using hiS
    have hsplit := sum_sdiff (f := x) (subset_univ T)
    have hrest : x i ≤ ∑ j ∈ univ \ T, x j :=
      single_le_sum (fun j _ => hnn j) hiT
    have htot : ∑ j, x j = 1 := hsum.trans hs.grand
    linarith [hnn i]
  · rintro ⟨hnn, hsum, hz⟩
    refine ⟨hsum.trans hs.grand.symm, fun S => ?_⟩
    rcases hs.zeroOne (S : Set Player) with h0 | h1
    · rw [h0]
      exact sum_nonneg fun j _ => hnn j
    · have hrest : ∑ j ∈ univ \ S, x j = 0 := by
        refine sum_eq_zero fun j hj => hz j fun hveto => ?_
        have : j ∈ (S : Set Player) := hveto _ h1
        simp_all
      have hsplit := sum_sdiff (f := x) (subset_univ S)
      rw [h1]
      linarith

/-- **The core of a simple game is nonempty exactly when some player has a veto** (Osborne and
Rubinstein 1994, Exercise 261.1). -/
theorem exists_isCoreAllocation_iff {v : CoopGame Player} (hs : IsSimple v) :
    (∃ x, IsCoreAllocation v x) ↔ ∃ i, IsVeto v i := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨-, hsum, hz⟩ := (isCoreAllocation_iff_veto hs x).1 hx
    by_contra hno
    simp only [not_exists] at hno
    have : ∑ i, x i = 0 := sum_eq_zero fun i _ => hz i (hno i)
    linarith
  · rintro ⟨i, hi⟩
    refine ⟨fun j => if j = i then 1 else 0, (isCoreAllocation_iff_veto hs _).2 ⟨?_, ?_, ?_⟩⟩
    · intro j
      split_ifs <;> norm_num
    · simp
    · intro j hj
      have : j ≠ i := fun h => hj (h ▸ hi)
      simp [this]

end Core

section Pivots

variable [Fintype Player] [DecidableEq Player]

open Classical in
/-- **Pivotal orders.** The orders of the players in which player `i` is pivotal for the coalition
`predecessors e i` of the players arriving before it. -/
noncomputable def pivotalOrders (v : CoopGame Player) (i : Player) :
    Finset (Fin (Fintype.card Player) ≃ Player) :=
  univ.filter fun e => IsPivotal v ↑(predecessors e i) i

/-- **Shapley–Shubik index as a pivot count** (Shapley and Shubik 1954; Osborne and Rubinstein
1994, Definition 291.2). In a monotone `0`/`1`-valued game on `n` players, the Shapley value of
player `i` is the number of orders in which `i` is pivotal for its predecessors, divided by
`n!`. -/
theorem shapleyFormula_eq_card_pivotalOrders_div {v : CoopGame Player} (hv : IsZeroOne v)
    (hm : Monotone v.charFun) (i : Player) :
    shapleyFormula v i =
      ((pivotalOrders v i).card : ℝ) / (Fintype.card Player).factorial := by
  classical
  rw [shapleyFormula_eq_average_marginal]
  congr 1
  rw [pivotalOrders, ← sum_boole]
  refine sum_congr rfl fun e _ => ?_
  change v.charFun ↑(insert i (predecessors e i)) - v.charFun ↑(predecessors e i) = _
  rw [coe_insert]
  convert marginal_eq_ite hv hm (↑(predecessors e i)) i

/-- **Monotone games give nonnegative Shapley values.** If `v.charFun` is monotone, then every
player's Shapley value is nonnegative. -/
theorem shapleyFormula_nonneg_of_monotone {v : CoopGame Player} (hm : Monotone v.charFun)
    (i : Player) : 0 ≤ shapleyFormula v i := by
  rw [shapleyFormula_eq_average_marginal]
  refine div_nonneg (sum_nonneg fun e _ => ?_) (by positivity)
  exact sub_nonneg.mpr (hm (coe_subset.mpr (subset_insert i _)))

/-- **Monotone zero-one games give nonnegative Shapley values.** -/
theorem shapleyFormula_nonneg {v : CoopGame Player} (hv : IsZeroOne v)
    (hm : Monotone v.charFun) (i : Player) : 0 ≤ shapleyFormula v i := by
  rw [shapleyFormula_eq_card_pivotalOrders_div hv hm]
  positivity

/-- **Positive power exactly at a pivot.** In a monotone `0`/`1`-valued game, the Shapley value
of player `i` is positive exactly when some order makes `i` pivotal for its predecessors. -/
theorem shapleyFormula_pos_iff {v : CoopGame Player} (hv : IsZeroOne v)
    (hm : Monotone v.charFun) (i : Player) :
    0 < shapleyFormula v i ↔ ∃ e, IsPivotal v ↑(predecessors e i) i := by
  classical
  rw [shapleyFormula_eq_card_pivotalOrders_div hv hm,
    div_pos_iff_of_pos_right (by positivity), Nat.cast_pos, card_pos, pivotalOrders,
    filter_nonempty_iff]
  simp

/-- **Positive power from a pivotal coalition.** In a monotone `0`/`1`-valued game, the Shapley
value of player `i` is positive exactly when `i` is pivotal for some finite coalition `S` not
containing it. -/
theorem shapleyFormula_pos_iff_exists_coalition {v : CoopGame Player} (hv : IsZeroOne v)
    (hm : Monotone v.charFun) (i : Player) :
    0 < shapleyFormula v i ↔ ∃ S : Finset Player, i ∉ S ∧ IsPivotal v ↑S i := by
  rw [shapleyFormula_pos_iff hv hm]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨predecessors e i, notMem_predecessors_self e i, he⟩
  · rintro ⟨S, hi, hS⟩
    have hcard : 0 < Fintype.card {e : Fin (Fintype.card Player) ≃ Player //
        predecessors e i = S} := by
      rw [card_orders_predecessors_eq i S hi]
      positivity
    obtain ⟨⟨e, he⟩⟩ := Fintype.card_pos_iff.mp hcard
    exact ⟨e, he ▸ hS⟩

end Pivots

end MathlibExt.GameTheory.SimpleGame
