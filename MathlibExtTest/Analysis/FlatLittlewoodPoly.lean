/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.FlatLittlewoodPoly

open MathlibExt.Analysis.FlatLittlewoodPolyWanted.FlatLittlewoodPoly
open scoped Polynomial

-- A single pair of constants serves two different degrees at once.
example : ∃ Δ δ : ℝ, 0 < δ ∧
    (∃ P : ℂ[X], IsLittlewoodPolynomial P ∧ P.natDegree = 2 ∧
      ∀ z : ℂ, ‖z‖ = 1 → δ * √2 ≤ ‖P.eval z‖ ∧ ‖P.eval z‖ ≤ Δ * √2) ∧
    (∃ P : ℂ[X], IsLittlewoodPolynomial P ∧ P.natDegree = 1000 ∧
      ∀ z : ℂ, ‖z‖ = 1 → δ * √1000 ≤ ‖P.eval z‖ ∧ ‖P.eval z‖ ≤ Δ * √1000) := by
  obtain ⟨Δ, δ, -, hδ, h⟩ := theorem_1_1
  refine ⟨Δ, δ, hδ, ?_, ?_⟩
  · simpa using h 2 le_rfl
  · simpa using h 1000 (by norm_num)

-- In particular a flat Littlewood polynomial of each degree has no zero on the unit circle.
example (n : ℕ) (hn : 2 ≤ n) : ∃ P : ℂ[X], IsLittlewoodPolynomial P ∧ P.natDegree = n ∧
    ∀ z : ℂ, ‖z‖ = 1 → P.eval z ≠ 0 := by
  obtain ⟨Δ, δ, -, hδ, h⟩ := theorem_1_1
  obtain ⟨P, hP, hdeg, hz⟩ := h n hn
  refine ⟨P, hP, hdeg, fun z hz1 hzero => ?_⟩
  have hlow := (hz z hz1).1
  rw [hzero, norm_zero] at hlow
  have hpos : 0 < δ * √(n : ℝ) :=
    mul_pos hδ (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n)))
  linarith
