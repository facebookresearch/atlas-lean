/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.ComplementaryFrames
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A non-orthogonal coordinate frame -/

@[expose] public section

open ContinuousLinearMap

private noncomputable def diagonal : ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ)

private noncomputable def horizontal : ℝ →L[ℝ] ℝ × ℝ := inl ℝ ℝ ℝ

-- The first coordinate along the diagonal, parallel to the horizontal axis, is the second
-- Cartesian coordinate. Using the orthogonal projection would give a different answer at (3, 7).
example : ((diagonal.coprod horizontal).inverse ((3, 7) : ℝ × ℝ)).1 = 7 := by
  let back := (snd ℝ ℝ ℝ).prod (fst ℝ ℝ ℝ - snd ℝ ℝ ℝ)
  have h : (diagonal.coprod horizontal).inverse = back := by
    apply inverse_eq
    · apply ContinuousLinearMap.ext
      rintro ⟨x, y⟩
      apply Prod.ext <;> simp [back, diagonal, horizontal]
    · apply ContinuousLinearMap.ext
      rintro ⟨x, y⟩
      apply Prod.ext <;> simp [back, diagonal, horizontal]
  rw [h]
  rfl
