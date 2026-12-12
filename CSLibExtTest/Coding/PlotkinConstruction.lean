/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.PlotkinConstruction
import Mathlib.Algebra.Field.ZMod

/-! # Checks for the Plotkin construction on one ternary coordinate -/

open Cslib.CodingTheory Cslib.CodingTheory.LinearCode

private abbrev A := LinearCode (ZMod 3) (Fin 1)

private lemma full_dist : (⊤ : A).minDist = 1 := by
  apply le_antisymm _ (one_le_minDist _)
  have h := minDist_le (C := (⊤ : A)) (c₁ := fun _ ↦ 1) (c₂ := 0) (by simp) (by simp)
    (fun e ↦ one_ne_zero (congrFun e 0))
  have hw : hammingDist (fun _ : Fin 1 ↦ (1 : ZMod 3)) 0 = 1 := by decide
  simpa only [hw, Nat.cast_one] using h

private lemma zero_dist : (⊥ : A).minDist = ⊤ := by
  rw [minDist_eq_minWeight, eq_top_iff, le_minWeight_iff]
  simp

-- The repeated block determines the distance when the second code is zero.
example : (plotkin (⊤ : A) ⊥).minDist = 2 := by simp [minDist_plotkin, full_dist, zero_dist]

-- A word supported in the right block determines the distance when the second code is full.
example : (plotkin (⊤ : A) ⊤).minDist = 1 := by simp [minDist_plotkin, full_dist]

-- In characteristic three the right symbol adds modulo three, rather than by XOR.
example : plotkinEncoder (⊤ : A) ⊤ (⟨fun _ ↦ 1, by simp⟩, ⟨fun _ ↦ 2, by simp⟩) =
    Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) := by
  funext i; cases i <;> decide +revert
