/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ImputationsAndCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open Finset
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.BondarevaShapleyWanted
open MathlibExt.GameTheory.Nucleolus

-- Two partners who earn `3` and `-1` alone and `2` together: zero surplus, one imputation.
open Classical in
private noncomputable def partners : CoopGame (Fin 2) where
  charFun S := (if 0 ∈ S then 3 else 0) + (if 1 ∈ S then -1 else 0)
  empty := by simp

private theorem partners_singleton (i : Fin 2) :
    partners.charFun {i} = if i = 0 then 3 else -1 := by
  fin_cases i <;> norm_num [partners]

example : imputations partners = {fun i => if i = 0 then 3 else -1} := by
  have hσ : ∑ i, partners.charFun {i} = partners.charFun Set.univ := by
    norm_num [partners_singleton, Fin.sum_univ_two, partners]
  rw [imputations_eq_singleton partners hσ]
  simp only [partners_singleton]

-- The additive game `(4, -2, 1)` with the grand coalition raised to `5`: surplus `2`.
open Classical in
private noncomputable def raised : CoopGame (Fin 3) where
  charFun S := if S = Set.univ then 5 else
    (if 0 ∈ S then 4 else 0) + (if 1 ∈ S then -2 else 0) + (if 2 ∈ S then 1 else 0)
  empty := by
    have : (∅ : Set (Fin 3)) ≠ Set.univ := Set.empty_ne_univ
    simp [this]

private theorem raised_singleton (i : Fin 3) :
    raised.charFun {i} = if i = 0 then 4 else if i = 1 then -2 else 1 := by
  have hne (j : Fin 3) : ({j} : Set (Fin 3)) ≠ Set.univ := fun h => by
    have h1 : (j + 1) ∈ ({j} : Set (Fin 3)) := h ▸ Set.mem_univ _
    fin_cases j <;> simp at h1
  fin_cases i <;> simp [raised, hne]

private theorem raised_sum_singleton : ∑ i, raised.charFun {i} = 3 := by
  simp only [raised_singleton, Fin.sum_univ_three]
  norm_num

private theorem raised_univ : raised.charFun Set.univ = 5 := by simp [raised]

-- The equal-surplus imputation `(14/3, -4/3, 5/3)` is the simplex point `t = (1/3, 1/3, 1/3)`.
example : (fun i : Fin 3 => if i = 0 then (14 / 3 : ℝ) else if i = 1 then -4 / 3 else 5 / 3) ∈
    imputations raised := by
  rw [imputations_eq_image_of_pos raised (by rw [raised_sum_singleton, raised_univ]; norm_num)]
  refine ⟨fun _ => 1 / 3, ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_three]⟩, ?_⟩
  funext i
  rw [raised_sum_singleton, raised_univ]
  simp only [raised_singleton]
  fin_cases i <;> norm_num

-- `(3, 1, 1)` is feasible but not an imputation: player `0` gets less than `4`.
example : (fun i : Fin 3 => if i = 0 then (3 : ℝ) else 1) ∈ preimputations raised ∧
    (fun i : Fin 3 => if i = 0 then (3 : ℝ) else 1) ∉ imputations raised := by
  refine ⟨?_, fun h => ?_⟩
  · change ∑ i : Fin 3, (if i = 0 then (3 : ℝ) else 1) = raised.charFun Set.univ
    rw [raised_univ, Fin.sum_univ_three]
    norm_num
  · have h0 := h.2 0
    rw [raised_singleton] at h0
    norm_num at h0

-- Standalone worths above the grand coalition's worth leave no imputations.
open Classical in
private noncomputable def overpromised : CoopGame (Fin 2) where
  charFun S := if S = ∅ then 0 else 1
  empty := by simp

example : imputations overpromised = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, imputations_nonempty_iff]
  simp [overpromised, Set.singleton_ne_empty, Set.univ_nonempty.ne_empty]

-- The positivity of the surplus is needed in the simplex form: here the surplus is `-1`, the
-- imputations are empty, and the image of the simplex still contains `t ↦ (1 - tᵢ)ᵢ`.
example : ¬ imputations overpromised =
    (fun t i => overpromised.charFun {i} +
      (overpromised.charFun Set.univ - ∑ j, overpromised.charFun {j}) * t i) ''
      {t : Fin 2 → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1} := by
  intro h
  have hempty : imputations overpromised = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty, imputations_nonempty_iff]
    simp [overpromised, Set.singleton_ne_empty, Set.univ_nonempty.ne_empty]
  rw [hempty] at h
  have hmem : (fun i => overpromised.charFun {i} +
      (overpromised.charFun Set.univ - ∑ j, overpromised.charFun {j}) * (fun _ => (1 / 2 : ℝ)) i) ∈
      (∅ : Set (Fin 2 → ℝ)) :=
    h ▸ ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_two]⟩, rfl⟩
  exact hmem

-- With no players every game has an imputation, the empty profile.
example (v : CoopGame (Fin 0)) : (imputations v).Nonempty := by
  rw [imputations_nonempty_iff]
  simp [Set.univ_eq_empty_iff.mpr inferInstance, v.empty]

-- The three-player majority game with `α = 2/3` (Osborne and Rubinstein, Example 259.1).
open Classical in
private noncomputable def majority : CoopGame (Fin 3) where
  charFun S := if S = Set.univ then 1 else if S.ncard = 2 then 2 / 3 else 0
  empty := by
    have : (∅ : Set (Fin 3)) ≠ Set.univ := Set.empty_ne_univ
    simp [this]

private theorem majority_charFun_le (S : Finset (Fin 3)) :
    majority.charFun (S : Set (Fin 3)) ≤ ∑ _i ∈ S, (1 / 3 : ℝ) := by
  have hS : S.card ≤ 3 := by simpa using S.card_le_univ
  rw [sum_const, nsmul_eq_mul]
  simp only [majority, Set.ncard_coe_finset, ← coe_univ, coe_inj]
  split_ifs with h1 h2
  · subst h1; norm_num
  · rw [h2]; norm_num
  · positivity

example : IsCoreAllocation majority (fun _ => 1 / 3) :=
  ⟨by norm_num [majority], majority_charFun_le⟩

-- Client: the core is convex, so the midpoint of two core allocations is one.
example (v : CoopGame (Fin 3)) (x y : Fin 3 → ℝ) (hx : IsCoreAllocation v x)
    (hy : IsCoreAllocation v y) : IsCoreAllocation v ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) :=
  convex_setOf_isCoreAllocation v hx hy (by norm_num) (by norm_num) (by norm_num)

-- Client: the core is closed in every game, even when it is empty.
example : IsClosed {x | IsCoreAllocation overpromised x} :=
  isClosed_setOf_isCoreAllocation overpromised

-- With no players the half-spaces impose nothing and the hyperplane is all of `Fin 0 → ℝ`.
example (v : CoopGame (Fin 0)) (x : Fin 0 → ℝ) : IsCoreAllocation v x := by
  have hmem : x ∈ {x | IsCoreAllocation v x} := by
    rw [setOf_isCoreAllocation_eq]
    refine ⟨?_, Set.mem_iInter.mpr fun S => ?_⟩
    · simp [Set.univ_eq_empty_iff.mpr inferInstance, v.empty]
    · simp [Subsingleton.elim S ∅, v.empty]
  exact hmem
