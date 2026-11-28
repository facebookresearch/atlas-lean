/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ChineseRestaurantUniformTable
import Mathlib.Tactic.NormNum

/-!
# Tests for the size of a uniformly chosen table

The empty restaurant; the values `e_0 = 1`, `e_1 = 1 / 2` and `e_2 = 5 / 12` of
`E[1 / (K_k + 1)]`, read off the normalisation; the full law for two and three customers
(`1/2, 1/2` and `5/12, 1/4, 1/3`, which a direct count over the five partitions of three
customers confirms); and the sizes that cannot occur. The real-valued probabilities of
`PMF.map` and `PMF.bind` on a finite type, on a point mass.
-/

@[expose] public section

open Finset

namespace MathlibExtTest.Biology.PopulationGenetics.ChineseRestaurant

open MathlibExt.Biology.PopulationGenetics.ChineseRestaurant

/-- With no customers there is no table: the law is the point mass at `0`. -/
example (θ : ℝ) (hθ : 0 < θ) : uniformTableSize θ hθ 0 = PMF.pure 0 := by
  have hπ : ∀ π : Finpartition (univ : Finset (Fin 0)), ¬ π.parts.Nonempty := fun π h ↦ by
    obtain ⟨B, hB⟩ := h
    obtain ⟨x, -⟩ := π.nonempty_of_mem_parts hB
    exact x.elim0
  simp [uniformTableSize, hπ]

private lemma meanInvTablesAddOne_zero : meanInvTablesAddOne 0 = 1 := by
  simpa using sum_meanInvTablesAddOne_div (n := 1) le_rfl

private lemma meanInvTablesAddOne_one : meanInvTablesAddOne 1 = 1 / 2 := by
  have h := sum_meanInvTablesAddOne_div (n := 2) (by norm_num)
  rw [show Icc 1 2 = {1, 2} by rfl, sum_pair (by norm_num)] at h
  norm_num [meanInvTablesAddOne_zero] at h
  linarith

private lemma meanInvTablesAddOne_two : meanInvTablesAddOne 2 = 5 / 12 := by
  have h := sum_meanInvTablesAddOne_div (n := 3) (by norm_num)
  rw [show Icc 1 3 = {1, 2, 3} by rfl, sum_insert (by decide), sum_pair (by norm_num)] at h
  norm_num [meanInvTablesAddOne_zero, meanInvTablesAddOne_one] at h
  linarith

/-- One customer: the only table has one customer. -/
example : (uniformTableSize 1 one_pos 1 1).toReal = 1 := by
  rw [uniformTableSize_one_apply le_rfl le_rfl]
  simp [meanInvTablesAddOne_zero]

/-- Two customers: a uniformly chosen table has one or two customers, each with
probability `1 / 2`. -/
example : (uniformTableSize 1 one_pos 2 1).toReal = 1 / 2 ∧
    (uniformTableSize 1 one_pos 2 2).toReal = 1 / 2 := by
  rw [uniformTableSize_one_apply (by norm_num) (by norm_num),
    uniformTableSize_one_apply (by norm_num) (by norm_num)]
  norm_num [meanInvTablesAddOne_zero, meanInvTablesAddOne_one]

/-- Three customers: sizes `1, 2, 3` with probabilities `5/12, 1/4, 1/3`. -/
example : (uniformTableSize 1 one_pos 3 1).toReal = 5 / 12 ∧
    (uniformTableSize 1 one_pos 3 2).toReal = 1 / 4 ∧
    (uniformTableSize 1 one_pos 3 3).toReal = 1 / 3 := by
  rw [uniformTableSize_one_apply (by norm_num) (by norm_num),
    uniformTableSize_one_apply (by norm_num) (by norm_num),
    uniformTableSize_one_apply (by norm_num) (by norm_num)]
  norm_num [meanInvTablesAddOne_zero, meanInvTablesAddOne_one, meanInvTablesAddOne_two]

/-- No table is empty, and none has more customers than the restaurant. -/
example : uniformTableSize 1 one_pos 3 0 = 0 ∧ uniformTableSize 1 one_pos 3 4 = 0 :=
  ⟨uniformTableSize_one_apply_eq_zero (by norm_num) (Or.inl rfl),
    uniformTableSize_one_apply_eq_zero (by norm_num) (Or.inr (by norm_num))⟩

/-- Mapping a point mass: the image of `pure 0` under `Fin.val` is `0` with probability one. -/
example : (((PMF.pure (0 : Fin 2)).map Fin.val) 0).toReal = 1 := by
  rw [PMF.toReal_map_apply_of_fintype]
  simp [PMF.pure_apply]

/-- Binding a point mass is applying the kernel. -/
example (g : Fin 2 → PMF ℕ) (b : ℕ) :
    (((PMF.pure (1 : Fin 2)).bind g) b).toReal = (g 1 b).toReal := by
  rw [PMF.toReal_bind_apply_of_fintype]
  simp [PMF.pure_apply]

end MathlibExtTest.Biology.PopulationGenetics.ChineseRestaurant
