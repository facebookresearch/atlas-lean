/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PosDef.PeriodizedGaussian

open Matrix

variable {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}

-- The periodized Gaussian unfolds to `√(det Y) ∑_{m ∈ ℤ^g} exp(-π t ‖x - m‖_Y²)`.
example (hY : Y.PosDef) (t : ℝ) (x : Fin g → ℝ) :
    hY.periodizedGaussian t x = √Y.det * ∑' m : Fin g → ℤ,
      Real.exp (-Real.pi * t * ((x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m))) :=
  rfl

-- For `t > 0` the series converges and the value is positive.
example (hY : Y.PosDef) {t : ℝ} (ht : 0 < t) (x : Fin g → ℝ) :
    (Summable fun m : Fin g → ℤ =>
      Real.exp (-Real.pi * t * ((x - Int.cast ∘ m) ⬝ᵥ Y *ᵥ (x - Int.cast ∘ m)))) ∧
      0 < hY.periodizedGaussian t x :=
  ⟨hY.summable_periodizedGaussian ht x, hY.periodizedGaussian_pos ht x⟩

-- `ℤ^g`-periodicity, also in the form `f_Y(t; x - k) = f_Y(t; x)`.
example (hY : Y.PosDef) (t : ℝ) (x : Fin g → ℝ) (k : Fin g → ℤ) :
    hY.periodizedGaussian t (x + Int.cast ∘ k) = hY.periodizedGaussian t x :=
  hY.periodizedGaussian_add_intCast t x k

example (hY : Y.PosDef) (t : ℝ) (x : Fin g → ℝ) (k : Fin g → ℤ) :
    hY.periodizedGaussian t (x - Int.cast ∘ k) = hY.periodizedGaussian t x := by
  rw [← hY.periodizedGaussian_add_intCast t (x - Int.cast ∘ k) k, sub_add_cancel]

-- At a lattice point, the term `m = k` alone gives `f_Y(t; k) ≥ √(det Y)` for `t > 0`.
example (hY : Y.PosDef) {t : ℝ} (ht : 0 < t) (k : Fin g → ℤ) :
    √Y.det ≤ hY.periodizedGaussian t (Int.cast ∘ k) := by
  have h := (hY.summable_periodizedGaussian ht (Int.cast ∘ k)).le_tsum k
    (fun _ _ => (Real.exp_pos _).le)
  simp only [sub_self, zero_dotProduct, mul_zero, Real.exp_zero] at h
  simpa [Matrix.PosDef.periodizedGaussian] using
    mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg Y.det)
