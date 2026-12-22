/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Convex.OrderPolytope
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fin.VecNotation

open Set OrderPolytope

private abbrev P := Fin 2 → ℝ
private abbrev vertices : Set P := {![0, 0], ![0, 1], ![1, 1]}

private theorem mono_two {x : P} : Monotone x ↔ x 0 ≤ x 1 := by
  refine ⟨fun h => h (by decide : (0 : Fin 2) ≤ 1), fun h => Fin.monotone_iff_le_succ.mpr ?_⟩
  intro i; fin_cases i; exact h

private theorem corners : {x : P | Monotone x ∧ ∀ i, x i = 0 ∨ x i = 1} = vertices := by
  ext x; constructor
  · rintro ⟨hm, hx⟩
    have h := mono_two.mp hm
    have he : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
    rcases hx 0 with ha | ha <;> rcases hx 1 with hb | hb
    · rw [he, ha, hb]; simp [vertices]
    · rw [he, ha, hb]; simp [vertices]
    · linarith
    · rw [he, ha, hb]; simp [vertices]
  · simp only [vertices, mem_insert_iff, mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    all_goals refine ⟨mono_two.mpr (by norm_num), fun i => ?_⟩; fin_cases i <;> norm_num

-- The original three points: the exact hull, including all three boundary edges.
example (x y : ℝ) : (![x, y] : P) ∈ convexHull ℝ vertices ↔ 0 ≤ x ∧ x ≤ y ∧ y ≤ 1 := by
  rw [← corners, convexHull_binary_eq]
  change (Monotone (![x, y] : P) ∧ ∀ i : Fin 2, ![x, y] i ∈ Icc 0 1) ↔ _
  rw [mono_two, Fin.forall_fin_two]; change (x ≤ y ∧ (0 ≤ x ∧ x ≤ 1) ∧ 0 ≤ y ∧ y ≤ 1) ↔ _
  constructor
  · rintro ⟨h, ⟨hx, -⟩, -, hy⟩; exact ⟨hx, h, hy⟩
  · rintro ⟨hx, h, hy⟩; exact ⟨h, ⟨hx, h.trans hy⟩, hx.trans h, hy⟩

-- A tied pair needs only two thresholds, not the third vertex of the triangle.
example : (fun _ : Fin 2 => (1 / 3 : ℝ)) ∈ convexHull ℝ ({![0, 0], ![1, 1]} : Set P) := by
  apply convexHull_mono _ (mem_convexHull_thresholds (x := fun _ : Fin 2 => (1 / 3 : ℝ))
    (fun _ => by constructor <;> norm_num))
  rintro _ ⟨t, -, rfl⟩
  by_cases h : t ≤ (1 / 3 : ℝ)
  · refine Or.inr ?_; ext i; fin_cases i <;> exact ite_eq_left h
  · refine Or.inl ?_; ext i; fin_cases i <;> exact ite_eq_right h

-- The midpoint of the diagonal belongs to the triangle, but is not one of its extreme points.
example : (convexHull ℝ vertices).extremePoints ℝ = vertices ∧
    (![1 / 2, 1 / 2] : P) ∉ (convexHull ℝ vertices).extremePoints ℝ := by
  have H : (convexHull ℝ vertices).extremePoints ℝ = vertices := by
    rw [← corners, convexHull_binary_eq, extremePoints_eq_binary]
  refine ⟨H, ?_⟩; rw [H, ← corners]
  intro h; rcases h.2 0 with h | h <;> norm_num at h
