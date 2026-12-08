/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranOpxTwoRowGrowingIff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Tests for two-row patterns of growing width -/

namespace MathlibExtTest.Combinatorics.ContinuousTuranOpxTwoRowGrowingIff

private theorem hmin_abs (n : ℝ) : IsLeast (Prod.fst '' ({(0, 0), (|n|, 1)} : Set (ℝ × ℝ))) 0 := by
  constructor
  · exact Set.mem_image_of_mem _ (Set.mem_insert _ _)
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact le_refl 0
    · exact abs_nonneg n

private theorem hmax_abs (n : ℝ) :
    IsGreatest (Prod.fst '' ({(0, 0), (|n|, 1)} : Set (ℝ × ℝ))) |n| := by
  constructor
  · exact Set.mem_image_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl))
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact abs_nonneg n
    · exact le_refl |n|

private theorem hy_abs (n : ℝ) (p : ℝ × ℝ)
    (hp : p ∈ ({(0, 0), (|n|, 1)} : Set (ℝ × ℝ))) : p.2 = 0 ∨ p.2 = 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem hmin_sq (n : ℝ) : IsLeast (Prod.fst '' ({(0, 0), (n ^ 2, 1)} : Set (ℝ × ℝ))) 0 := by
  constructor
  · exact Set.mem_image_of_mem _ (Set.mem_insert _ _)
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact le_refl 0
    · exact sq_nonneg n

private theorem hmax_sq (n : ℝ) :
    IsGreatest (Prod.fst '' ({(0, 0), (n ^ 2, 1)} : Set (ℝ × ℝ))) (n ^ 2) := by
  constructor
  · exact Set.mem_image_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl))
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact sq_nonneg n
    · exact le_refl (n ^ 2)

private theorem hy_sq (n : ℝ) (p : ℝ × ℝ)
    (hp : p ∈ ({(0, 0), (n ^ 2, 1)} : Set (ℝ × ℝ))) : p.2 = 0 ∨ p.2 = 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem width_abs : ∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℝ) in Filter.atTop, n ^ (1 - ε) ≤ |n| := by
  intro ε hε
  refine (Filter.eventually_ge_atTop 1).mono fun n hn1 => ?_
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn1
  have habs : |n| = n := abs_of_pos hn0
  rw [habs]
  have hle : (1 - ε) ≤ (1 : ℝ) := by linarith
  have h1 : n ^ (1 - ε) ≤ n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hle
  rw [Real.rpow_one] at h1
  exact h1

private theorem width_sq : ∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℝ) in Filter.atTop, n ^ (1 - ε) ≤ n ^ 2 := by
  intro ε hε
  refine (Filter.eventually_ge_atTop 1).mono fun n hn1 => ?_
  have hle : (1 - ε) ≤ (2 : ℝ) := by linarith
  have h1 : n ^ (1 - ε) ≤ n ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hle
  have h2 : n ^ (2 : ℝ) = n ^ 2 := Real.rpow_two n
  rw [h2] at h1
  exact h1

example : ∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℝ) in Filter.atTop,
    n ^ (2 - ε) ≤ MetaMathlibExt.opx n ({(0, 0), (|n|, 1)} : Set (ℝ × ℝ)) :=
  (MetaMathlibExt.opx_two_row_growing_iff _ _ hmin_abs hmax_abs hy_abs).mpr width_abs

example : ∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℝ) in Filter.atTop,
    n ^ (2 - ε) ≤ MetaMathlibExt.opx n ({(0, 0), (n ^ 2, 1)} : Set (ℝ × ℝ)) :=
  (MetaMathlibExt.opx_two_row_growing_iff _ _ hmin_sq hmax_sq hy_sq).mpr width_sq

private theorem hmin_one (_n : ℝ) :
    IsLeast (Prod.fst '' ({(0, 0), (1, 1)} : Set (ℝ × ℝ))) 0 := by
  constructor
  · exact Set.mem_image_of_mem _ (Set.mem_insert _ _)
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact le_refl 0
    · exact zero_le_one

private theorem hmax_one (_n : ℝ) :
    IsGreatest (Prod.fst '' ({(0, 0), (1, 1)} : Set (ℝ × ℝ))) 1 := by
  constructor
  · exact Set.mem_image_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl))
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact zero_le_one
    · exact le_refl 1

private theorem hy_one (_n : ℝ) (p : ℝ × ℝ)
    (hp : p ∈ ({(0, 0), (1, 1)} : Set (ℝ × ℝ))) : p.2 = 0 ∨ p.2 = 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem not_width_one :
    ¬ ∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℝ) in Filter.atTop, n ^ (1 - ε) ≤ 1 := by
  intro h
  have hev := h (1 / 2) (by norm_num)
  have hexp : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hgt : ∀ᶠ (n : ℝ) in Filter.atTop, (1 : ℝ) < n ^ ((1 : ℝ) - 1 / 2) := by
    rw [hexp]
    exact (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually_gt_atTop 1
  have hfreq : ∃ᶠ (n : ℝ) in Filter.atTop, (1 : ℝ) < n ^ ((1 : ℝ) - 1 / 2) :=
    hgt.frequently
  have hnot : ∀ᶠ (n : ℝ) in Filter.atTop, ¬ (1 : ℝ) < n ^ ((1 : ℝ) - 1 / 2) :=
    hev.mono fun n hn => not_lt.mpr hn
  exact hfreq hnot

example : ¬ ∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℝ) in Filter.atTop,
    n ^ (2 - ε) ≤ MetaMathlibExt.opx n ({(0, 0), (1, 1)} : Set (ℝ × ℝ)) := by
  intro hopx
  exact not_width_one
    ((MetaMathlibExt.opx_two_row_growing_iff _ _ hmin_one hmax_one hy_one).mp hopx)

end MathlibExtTest.Combinatorics.ContinuousTuranOpxTwoRowGrowingIff
