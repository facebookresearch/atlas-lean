/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SimpleGame
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Finset
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.BondarevaShapleyWanted
open MathlibExt.GameTheory.SimpleGame

/-! ### A dictator game: player `0` decides alone -/

open Classical in
private noncomputable def dictator : CoopGame (Fin 2) where
  charFun S := if (0 : Fin 2) ∈ S then 1 else 0
  empty := by simp

private theorem isSimple_dictator : IsSimple dictator :=
  ⟨fun S => by simp only [dictator]; split_ifs <;> simp, by simp [dictator]⟩

private theorem monotone_dictator : Monotone dictator.charFun := by
  intro S T hST
  simp only [dictator]
  split_ifs with h1 h2 <;> first | exact absurd (hST h1) h2 | norm_num

-- The dictator has a veto; the other player does not, as `{0}` wins without it.
private theorem isVeto_dictator_zero : IsVeto dictator 0 := fun S hS => by
  by_contra h
  simp [IsWinning, dictator, h] at hS

example : ¬ IsVeto dictator 1 := fun h => by
  have := h {0} (by simp [IsWinning, dictator])
  simp at this

-- The core contains `(1, 0)` and not the equal split.
example : IsCoreAllocation dictator ![1, 0] := by
  rw [isCoreAllocation_iff_veto isSimple_dictator]
  refine ⟨fun i => by fin_cases i <;> simp, by simp, fun i hi => ?_⟩
  fin_cases i
  · exact absurd isVeto_dictator_zero hi
  · simp

example : ¬ IsCoreAllocation dictator ![1 / 2, 1 / 2] := by
  rw [isCoreAllocation_iff_veto isSimple_dictator]
  rintro ⟨-, -, hz⟩
  have := hz 1 fun h => by simpa using h {0} (by simp [IsWinning, dictator])
  norm_num at this

-- A nonempty core, from the veto player.
example : ∃ x, IsCoreAllocation dictator x :=
  (exists_isCoreAllocation_iff isSimple_dictator).2 ⟨0, isVeto_dictator_zero⟩

-- The dictator has positive power: it is pivotal in the identity order.
example : 0 < shapleyFormula dictator 0 := by
  rw [shapleyFormula_pos_iff isSimple_dictator.zeroOne monotone_dictator]
  refine ⟨(finCongr (Fintype.card_fin 2)).trans (Equiv.refl _), ?_⟩
  have hp : predecessors ((finCongr (Fintype.card_fin 2)).trans (Equiv.refl (Fin 2))) 0 = ∅ := by
    decide
  rw [hp]
  simp [IsPivotal, dictator]

-- The empty coalition witnesses the same positive power without naming an order.
example : 0 < shapleyFormula dictator 0 :=
  (shapleyFormula_pos_iff_exists_coalition isSimple_dictator.zeroOne monotone_dictator 0).2
    ⟨∅, by simp, by simp [IsPivotal, dictator]⟩

-- The other player is never pivotal, so it has no power.
example : shapleyFormula dictator 1 = 0 := by
  have hnot : ¬ 0 < shapleyFormula dictator 1 := by
    rw [shapleyFormula_pos_iff isSimple_dictator.zeroOne monotone_dictator]
    rintro ⟨e, h0, h1⟩
    simp only [dictator] at h0 h1
    split_ifs at h0 h1 with ha hb <;> simp_all
  exact le_antisymm (not_lt.mp hnot)
    (shapleyFormula_nonneg isSimple_dictator.zeroOne monotone_dictator 1)

/-! ### A simple game that is not monotone

Only `{0}` and the grand coalition win. The core characterization still applies, but player `1`
has a marginal contribution of `-1` at `{0}`, so the zero-one reading of marginal contributions
needs monotonicity. -/

open Classical in
private noncomputable def nonmonotone : CoopGame (Fin 3) where
  charFun S := if S = {0} ∨ S = Set.univ then 1 else 0
  empty := by
    have h0 : (∅ : Set (Fin 3)) ≠ {0} := (Set.singleton_nonempty 0).ne_empty.symm
    simp [h0, Set.empty_ne_univ]

private theorem isSimple_nonmonotone : IsSimple nonmonotone :=
  ⟨fun S => by simp only [nonmonotone]; split_ifs <;> simp, by simp [nonmonotone]⟩

private theorem insert_one_zero_ne : (insert 1 {0} : Set (Fin 3)) ≠ {0} ∧
    (insert 1 {0} : Set (Fin 3)) ≠ Set.univ := by
  constructor
  · intro h
    have : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ Set.mem_insert 1 {0}
    simp at this
  · intro h
    have : (2 : Fin 3) ∈ (insert 1 {0} : Set (Fin 3)) := h ▸ Set.mem_univ 2
    simp at this

example : nonmonotone.charFun (insert 1 {0}) - nonmonotone.charFun {0} = -1 := by
  simp [nonmonotone, insert_one_zero_ne]

example : ¬ IsPivotal nonmonotone {0} 1 := by
  simp [IsPivotal, nonmonotone]

example : ¬ Monotone nonmonotone.charFun := fun h => by
  have := h (Set.subset_insert 1 ({0} : Set (Fin 3)))
  simp [nonmonotone, insert_one_zero_ne] at this
  linarith

-- `marginal_eq_one_iff` needs no monotonicity: here the marginal is not `1` and there is no pivot.
example : ¬ (nonmonotone.charFun (insert 1 {0}) - nonmonotone.charFun {0} = 1) :=
  fun h => by
    rw [marginal_eq_one_iff isSimple_nonmonotone.zeroOne] at h
    simp [IsPivotal, nonmonotone] at h

-- Player `0` is in both winning coalitions, so it has a veto and the core is `(1, 0, 0)`.
private theorem isVeto_nonmonotone_zero : IsVeto nonmonotone 0 := fun S hS => by
  simp only [IsWinning, nonmonotone] at hS
  split_ifs at hS with h
  · rcases h with rfl | rfl <;> simp
  · simp at hS

example : IsCoreAllocation nonmonotone ![1, 0, 0] := by
  rw [isCoreAllocation_iff_veto isSimple_nonmonotone]
  refine ⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_three], fun i hi => ?_⟩
  fin_cases i
  · exact absurd isVeto_nonmonotone_zero hi
  · simp
  · simp

/-! ### Games that are not simple -/

-- The zero game: the grand coalition does not win.
example : ¬ IsSimple (0 : CoopGame (Fin 2)) := fun h => by
  have := h.grand
  change (0 : ℝ) = 1 at this
  norm_num at this

-- A game worth `2` on the grand coalition is not zero-one.
open Classical in
example : ¬ IsZeroOne
    (⟨fun S => if S = Set.univ then 2 else 0, by simp [Set.empty_ne_univ]⟩ : CoopGame (Fin 2)) :=
  fun h => by rcases h Set.univ with h | h <;> norm_num at h

-- Monotonicity alone suffices for nonnegative Shapley values, without `IsZeroOne`.
example (i : Fin 2) : 0 ≤ shapleyFormula ((2 : ℝ) • dictator) i := by
  refine shapleyFormula_nonneg_of_monotone ?_ i
  intro S T hST
  change 2 * dictator.charFun S ≤ 2 * dictator.charFun T
  linarith [monotone_dictator hST]

-- Named-argument regression test for `shapleyFormula_nonneg`.
example (i : Fin 2) : 0 ≤ shapleyFormula dictator i :=
  shapleyFormula_nonneg (hv := isSimple_dictator.zeroOne) (hm := monotone_dictator) i

/-! ### Concrete pivot counts and a no-veto simple game with an empty core -/

-- In the two-player dictator game, player `0` is pivotal in both orders (`2 / 2! = 1`) and
-- player `1` in none (`0 / 2! = 0`).
example : (pivotalOrders dictator 0).card = 2 ∧ shapleyFormula dictator 0 = 1 := by
  classical
  have hall : pivotalOrders dictator 0 = univ := by
    ext e
    rw [pivotalOrders, mem_filter]
    have hnot : (0 : Fin 2) ∉ predecessors e 0 := notMem_predecessors_self e 0
    simp [IsPivotal, dictator, hnot]
  have hcard : (pivotalOrders dictator 0).card = 2 := by
    rw [hall, card_univ, Fintype.card_equiv (finCongr (Fintype.card_fin 2))]
    decide
  refine ⟨hcard, ?_⟩
  rw [shapleyFormula_eq_card_pivotalOrders_div isSimple_dictator.zeroOne monotone_dictator,
    hcard, Fintype.card_fin]
  norm_num [Nat.factorial]

example : (pivotalOrders dictator 1).card = 0 := by
  classical
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro e he
  rw [pivotalOrders, mem_filter] at he
  rcases he.2 with ⟨h0, h1⟩
  simp only [dictator] at h0 h1
  split_ifs at h0 h1 <;> simp_all

-- Three-player majority: a coalition wins iff it has at least two members.
open Classical in
private noncomputable def majority3 : CoopGame (Fin 3) where
  charFun S := if 2 ≤ (univ.filter (· ∈ S)).card then 1 else 0
  empty := by simp

private theorem majority3_coe (T : Finset (Fin 3)) :
    majority3.charFun ↑T = if 2 ≤ T.card then 1 else 0 := by
  classical
  have h : univ.filter (· ∈ (T : Set (Fin 3))) = T := by
    ext i
    simp
  simp only [majority3]
  congr 2
  convert congrArg card h

private theorem isSimple_majority3 : IsSimple majority3 := by
  refine ⟨fun S => ?_, ?_⟩
  · simp only [majority3]
    split_ifs <;> simp
  · rw [← coe_univ, majority3_coe]
    simp

-- Nobody has a veto in three-player majority, so its core is empty.
private theorem not_isVeto_majority3 (i : Fin 3) : ¬ IsVeto majority3 i := by
  intro h
  have hw : IsWinning majority3 ↑(univ.erase i) := by
    rw [IsWinning, majority3_coe, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    norm_num
  have hi := h _ hw
  simp at hi

example : ¬ ∃ x, IsCoreAllocation majority3 x := by
  rw [exists_isCoreAllocation_iff isSimple_majority3]
  rintro ⟨i, hi⟩
  exact not_isVeto_majority3 i hi
