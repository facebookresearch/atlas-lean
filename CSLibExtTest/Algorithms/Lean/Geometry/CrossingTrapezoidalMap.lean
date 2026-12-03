/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Algorithms.Lean.Geometry.CrossingTrapezoidalMap
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Regression cases for crossing events, the first obstacle, and a box-side launch. -/

open Set Cslib.Algorithms.Lean.Geometry.CrossingTrapezoidalMap

noncomputable section

local notation "Pt" => ℝ × ℝ
local notation "Seg" => Pt × Pt

private def rising : Seg := ((0, 0), (1, 1))
private def falling : Seg := ((1 / 4, 3 / 4), (3 / 4, 1 / 4))
private noncomputable def pair : Finset Seg := {rising, falling}

-- The midpoint is strictly inside both segments, not an endpoint of either.
example : ((1 / 2, 1 / 2) : Pt) ∈ events pair := by
  right
  refine ⟨rising, by simp [pair], falling, by simp [pair], by norm_num [rising, falling], ?_, ?_⟩
  · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext <;> norm_num [rising]
  · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext <;> norm_num [falling]

private def shelf : Seg := ((1 / 4, 3 / 4), (3 / 4, 3 / 4))

-- Reaching the first hit is allowed; continuing beyond it on the same ray is not.
example : ((1 / 2, 3 / 4) : Pt) ∈ verticalExtension {shelf} (1 / 2, 1 / 2) := by
  refine ⟨by norm_num, rfl, ?_⟩
  rintro ⟨y, hy, h⟩
  have hy' : (1 / 2 : ℝ) < y ∧ y < 3 / 4 := by norm_num at hy; exact hy
  rcases h with hx | hx | rfl | rfl | ⟨s, hs, hseg⟩
  · norm_num at hx
  · norm_num at hx
  · norm_num at hy'
  · norm_num at hy'
  · rw [Finset.mem_singleton.mp hs] at hseg
    obtain ⟨a, b, _, _, hab, he⟩ := hseg
    have eq := congrArg Prod.snd he
    norm_num [shelf] at eq
    linarith [hy'.2]

example : ((1 / 2, 1) : Pt) ∉ verticalExtension {shelf} (1 / 2, 1 / 2) := by
  intro h
  apply h.2.2
  refine ⟨3 / 4, by norm_num, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
  refine ⟨shelf, by simp, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  ext <;> norm_num [shelf]

example : ((0, 1 / 4) : Pt) ∉ verticalExtension ∅ (0, 3 / 4) := by
  intro h
  exact h.2.2 ⟨1 / 2, by norm_num, Or.inl rfl⟩
