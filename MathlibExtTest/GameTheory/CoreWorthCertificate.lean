/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CoreWorthCertificate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Finset
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.BondarevaShapleyWanted
open MathlibExt.GameTheory.ApproximateCore

/-! ### Three players: a majority table and a veto table -/

-- A coalition of three players wins with at least two members.
open Classical in
private noncomputable def majority : CoopGame (Fin 3) where
  charFun S := if 2 ≤ (univ.filter (· ∈ S)).card then 1 else 0
  empty := by simp

-- A coalition wins when it contains player `0` and one of the others.
open Classical in
private noncomputable def veto : CoopGame (Fin 3) where
  charFun S := if 0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S) then 1 else 0
  empty := by simp

private theorem majority_coe (T : Finset (Fin 3)) :
    majority.charFun ↑T = if 2 ≤ T.card then 1 else 0 := by
  classical
  have h : univ.filter (· ∈ (T : Set (Fin 3))) = T := by
    ext i
    simp
  simp only [majority]
  congr 2
  convert congrArg card h

private theorem veto_coe (T : Finset (Fin 3)) :
    veto.charFun ↑T = if 0 ∈ T ∧ (1 ∈ T ∨ 2 ∈ T) then 1 else 0 := by
  simp [veto]

-- Weight `1/2` on each pair.
private noncomputable def halfPairs (S : Finset (Fin 3)) : ℝ :=
  if S.card = 2 then 1 / 2 else 0

private theorem isBalancedWeights_halfPairs : IsBalancedWeights halfPairs := by
  refine ⟨by simp [halfPairs], fun S => ?_, fun j => ?_⟩
  · unfold halfPairs
    split_ifs <;> norm_num
  · have hc : ((univ.filter (j ∈ ·)).filter fun S : Finset (Fin 3) => S.card = 2).card = 2 := by
      revert j
      decide
    unfold halfPairs
    rw [← sum_filter, sum_const, hc]
    norm_num

/-! ### A positive gap: the majority table -/

-- The half-pair weights give the majority table weighted worth `3/2 > 1 = v(N)`.
private theorem sum_halfPairs_majority :
    ∑ S : Finset (Fin 3), halfPairs S * majority.charFun ↑S = 3 / 2 := by
  have hterm (S : Finset (Fin 3)) :
      halfPairs S * majority.charFun ↑S = if S.card = 2 then 1 / 2 else 0 := by
    rw [majority_coe]
    unfold halfPairs
    split_ifs <;> first | omega | norm_num
  have hc : (univ.filter fun S : Finset (Fin 3) => S.card = 2).card = 3 := by decide
  rw [sum_congr rfl fun S _ => hterm S, ← sum_filter, sum_const, hc]
  norm_num

private theorem majority_univ : majority.charFun Set.univ = 1 := by
  rw [← coe_univ, majority_coe]
  simp

example : ¬ ∃ x, IsCoreAllocation majority x :=
  (not_exists_isCoreAllocation_iff_exists_balancedGap majority).2
    ⟨halfPairs, isBalancedWeights_halfPairs, by rw [sum_halfPairs_majority, majority_univ]; norm_num⟩

-- The same certificate refutes one specific candidate, the equal split.
example : ¬ IsCoreAllocation majority (fun _ => 1 / 3) :=
  not_isCoreAllocation_of_balancedGap isBalancedWeights_halfPairs
    (by rw [sum_halfPairs_majority, majority_univ]; norm_num) _

/-! ### An equality gap is not a certificate: the veto table -/

-- On the veto table the half-pair weights reach exactly `1 = v(N)`: two pairs win, one loses.
private theorem sum_halfPairs_veto :
    ∑ S : Finset (Fin 3), halfPairs S * veto.charFun ↑S = 1 := by
  have key : ∀ S : Finset (Fin 3), S.card = 2 → ((0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S)) ↔ 0 ∈ S) := by
    decide
  have hterm (S : Finset (Fin 3)) : halfPairs S * veto.charFun ↑S =
      if S.card = 2 ∧ 0 ∈ S then 1 / 2 else 0 := by
    rw [veto_coe]
    unfold halfPairs
    by_cases h2 : S.card = 2
    · simp only [h2, ite_true, true_and, key S h2]
      split_ifs <;> norm_num
    · simp [h2]
  have hc : (univ.filter fun S : Finset (Fin 3) => S.card = 2 ∧ 0 ∈ S).card = 2 := by decide
  rw [sum_congr rfl fun S _ => hterm S, ← sum_filter, sum_const, hc]
  norm_num

private theorem veto_univ : veto.charFun Set.univ = 1 := by
  rw [← coe_univ, veto_coe]
  simp

-- `(1, 0, 0)` is a core allocation of the veto table.
private theorem isCoreAllocation_veto : IsCoreAllocation veto ![1, 0, 0] := by
  have hcast : (![1, 0, 0] : Fin 3 → ℝ) = fun i => (((![1, 0, 0] : Fin 3 → ℕ) i : ℕ) : ℝ) := by
    funext i
    fin_cases i <;> simp
  have key : ∀ S : Finset (Fin 3),
      (if 0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S) then 1 else 0) ≤ ∑ i ∈ S, (![1, 0, 0] : Fin 3 → ℕ) i := by
    decide
  refine ⟨by rw [veto_univ, Fin.sum_univ_three]; norm_num, fun S => ?_⟩
  rw [veto_coe, hcast]
  have := key S
  split_ifs at this ⊢ <;> push_cast <;> exact_mod_cast this

-- The veto table has a core allocation, so every balanced family stays at or below `v(N)`; the
-- half-pair family meets it with equality.
example : ∀ w : Finset (Fin 3) → ℝ, IsBalancedWeights w →
    ∑ S : Finset (Fin 3), w S * veto.charFun ↑S ≤ veto.charFun Set.univ :=
  (isBalanced_iff_forall_isBalancedWeights veto).1 ((bondareva_shapley veto).1
    ⟨_, isCoreAllocation_veto⟩)

example : ∑ S : Finset (Fin 3), halfPairs S * veto.charFun ↑S = veto.charFun Set.univ := by
  rw [sum_halfPairs_veto, veto_univ]

/-! ### Two players worth `1` alone and `0` together -/

private noncomputable def apart : CoopGame (Fin 2) where
  charFun S := by
    classical
    exact if S = {0} ∨ S = {1} then 1 else 0
  empty := by
    simp only [Set.empty_ne_singleton, or_self, ite_false]

private theorem apart_singleton (i : Fin 2) : apart.charFun {i} = 1 := by
  simp only [apart]
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl <;> simp

private theorem apart_univ : apart.charFun Set.univ = 0 := by
  have h0 : (Set.univ : Set (Fin 2)) ≠ {0} := fun h => by
    have := h ▸ Set.mem_univ (1 : Fin 2)
    simp at this
  have h1 : (Set.univ : Set (Fin 2)) ≠ {1} := fun h => by
    have := h ▸ Set.mem_univ (0 : Fin 2)
    simp at this
  simp only [apart, h0, h1, or_self, ite_false]

-- The singleton weights give the positive gap `1 + 1 > 0`.
example : ¬ ∃ x, IsCoreAllocation apart x := by
  refine (not_exists_isCoreAllocation_iff_exists_balancedGap apart).2
    ⟨fun S => if S.card = 1 then 1 else 0, ⟨by simp, fun S => by split_ifs <;> norm_num,
      fun j => ?_⟩, ?_⟩
  · rw [← sum_filter]
    have hc : ((univ.filter (j ∈ ·)).filter fun S : Finset (Fin 2) => S.card = 1).card = 1 := by
      revert j
      decide
    rw [sum_const, hc]
    norm_num
  · have hterm (S : Finset (Fin 2)) :
        (if S.card = 1 then (1 : ℝ) else 0) * apart.charFun ↑S = if S.card = 1 then 1 else 0 := by
      split_ifs with h
      · obtain ⟨a, rfl⟩ := card_eq_one.mp h
        rw [coe_singleton, apart_singleton, one_mul]
      · rw [zero_mul]
    have hc : (univ.filter fun S : Finset (Fin 2) => S.card = 1).card = 2 := by decide
    rw [sum_congr rfl fun S _ => hterm S, ← sum_filter, sum_const, hc, apart_univ]
    norm_num

/-! ### No players -/

-- With no players the zero allocation is in the core, so no balanced family has a positive gap.
example (v : CoopGame (Fin 0)) : ¬ ∃ w : Finset (Fin 0) → ℝ, IsBalancedWeights w ∧
    v.charFun Set.univ < ∑ S : Finset (Fin 0), w S * v.charFun ↑S := by
  rw [← not_exists_isCoreAllocation_iff_exists_balancedGap, not_not]
  refine ⟨fun _ => 0, ?_, fun S => ?_⟩
  · rw [show (Set.univ : Set (Fin 0)) = ∅ from Set.univ_eq_empty_iff.mpr inferInstance, v.empty]
    simp
  · rw [Subsingleton.elim S ∅, coe_empty, v.empty]
    simp
