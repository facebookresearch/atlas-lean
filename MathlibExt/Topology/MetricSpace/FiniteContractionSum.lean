/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

/-!
# A uniform contraction constant for finitely many contractions

If `g i : ℝ → ℝ` are finitely many contractions with constants `c i ∈ [0, 1)`, then the product map
`u ↦ (g i (u i))` is a contraction for the `ℓ¹` distance: some `M ∈ [0, 1)` satisfies
`∑ |g i (u i) - g i (v i)| ≤ M ∑ |u i - v i|`.

## Main declarations

* `exists_lt_one_sum_abs_sub_le_of_contractions`
-/

@[expose] public section

open scoped BigOperators

/-- Finitely many contractions `g i` with constants `c i ∈ [0, 1)` have a common `M ∈ [0, 1)` with
`∑ |g i (u i) - g i (v i)| ≤ M ∑ |u i - v i|`. -/
theorem exists_lt_one_sum_abs_sub_le_of_contractions
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : ι → ℝ → ℝ) (c : ι → ℝ)
    (hc : ∀ i, c i ∈ Set.Ico 0 1)
    (hg : ∀ i x y, |g i x - g i y| ≤ c i * |x - y|) :
    ∃ M : ℝ, M ∈ Set.Ico 0 1 ∧
      ∀ u v : ι → ℝ,
        ∑ i, |g i (u i) - g i (v i)| ≤ M * ∑ i, |u i - v i| := by
  classical
  let s : Finset ℝ := Finset.univ.image c
  have hs : s.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨c i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  let M : ℝ := s.max' hs
  have hcM : ∀ i, c i ≤ M := by
    intro i
    exact s.le_max' (c i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (hc i).1.trans (hcM i)
  have hM_lt : LT.lt M 1 := by
    apply (Finset.max'_lt_iff s hs).mpr
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact (hc i).2
  refine ⟨M, ⟨hM_nonneg, hM_lt⟩, ?_⟩
  intro u v
  calc
    ∑ i, |g i (u i) - g i (v i)|
        ≤ ∑ i, c i * |u i - v i| := Finset.sum_le_sum fun i _ => hg i (u i) (v i)
    _ ≤ ∑ i, M * |u i - v i| := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hcM i) (abs_nonneg _)
    _ = M * ∑ i, |u i - v i| := by rw [Finset.mul_sum]
