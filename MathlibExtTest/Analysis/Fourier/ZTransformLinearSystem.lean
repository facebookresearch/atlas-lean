/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.ZTransformLinearSystem

/-! # Tests for `MathlibExt.Analysis.Fourier.ZTransform.zTransformOneSided_linearSystem`

* A concrete one-dimensional system: `A = 0`, `B = 0`, `C = 2`, `D = 0`, zero input and
  `x₀ = 1`. The state is `1, 0, 0, …`, the bounds hold with `M_A = ‖1‖`, `r_A = 0` and
  `M_u = r_u = 0`, and at `z = 1` the theorem gives `X(1) = (1 · I - 0)⁻¹ (1 · x₀) = x₀` and
  `Y(1) = 2 X(1) = 2`.
* For an arbitrary system satisfying the bounds and a zero initial state, the output transform is
  the transfer matrix applied to the input transform.
-/

open scoped Matrix Matrix.Norms.Operator

namespace MathlibExtTest.Analysis.Fourier.ZTransformLinearSystem

open MathlibExt.Analysis.Fourier.ZTransform

/-- The state `1, 0, 0, …` of the one-dimensional system with `A = 0` and zero input. -/
private def pulse (k : ℕ) : Fin 1 → ℂ := if k = 0 then ![1] else 0

/-- For the system `x (k + 1) = 0`, `x 0 = 1` with output `y = 2 x`, the state transform at
`z = 1` is `x₀ = 1` and the output transform is `2`. -/
example :
    (fun i => zTransformOneSided (fun k => pulse k i) 1) = ![1] ∧
      (fun l => zTransformOneSided (fun k => ((2 : ℂ) • pulse k) l) 1) = ![2] := by
  have h := zTransformOneSided_linearSystem (0 : Matrix (Fin 1) (Fin 1) ℂ)
    (0 : Matrix (Fin 1) (Fin 1) ℂ) ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
    (0 : Matrix (Fin 1) (Fin 1) ℂ) ![1] (fun _ => 0) pulse (fun k => (2 : ℂ) • pulse k)
    (by simp [pulse]) (fun k => by simp [pulse]) (fun k => by simp [Matrix.smul_mulVec])
    (MA := ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖) (Mu := 0) (rA := 0) (ru := 0)
    (norm_nonneg _) le_rfl le_rfl le_rfl
    (fun k => by rcases k with _ | k <;> simp)
    (fun k => by simp) (z := 1) one_ne_zero (by simp)
  obtain ⟨-, -, ⟨hX, hY⟩, -⟩ := h
  simp only [one_smul, sub_zero, inv_one, Matrix.one_mulVec, Matrix.zero_mulVec,
    add_zero] at hX hY
  refine ⟨hX, ?_⟩
  rw [hY, Matrix.smul_mulVec, Matrix.one_mulVec, hX]
  ext i
  fin_cases i
  simp

/-- With a zero initial state, the output transform is the transfer matrix applied to the input
transform. -/
example {N k p : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin N) (Fin k) ℂ)
    (C : Matrix (Fin p) (Fin N) ℂ) (D : Matrix (Fin p) (Fin k) ℂ) (u : ℕ → Fin k → ℂ)
    (x : ℕ → Fin N → ℂ) (y : ℕ → Fin p → ℂ) (hx0 : x 0 = 0)
    (hx : ∀ n, x (n + 1) = A *ᵥ x n + B *ᵥ u n) (hy : ∀ n, y n = C *ᵥ x n + D *ᵥ u n)
    {MA Mu rA ru : ℝ} (hMA : 0 ≤ MA) (hMu : 0 ≤ Mu) (hrA : 0 ≤ rA) (hru : 0 ≤ ru)
    (hA : ∀ n : ℕ, ‖A ^ n‖ ≤ MA * rA ^ n) (hu : ∀ n, ‖u n‖ ≤ Mu * ru ^ n) {z : ℂ}
    (hz0 : z ≠ 0) (hz : max rA ru < ‖z‖) :
    (fun l => zTransformOneSided (fun n => y n l) z) =
      (C * (z • (1 : Matrix (Fin N) (Fin N) ℂ) - A)⁻¹ * B + D) *ᵥ
        fun j => zTransformOneSided (fun n => u n j) z :=
  (zTransformOneSided_linearSystem A B C D 0 u x y hx0 hx hy hMA hMu hrA hru hA hu hz0
    hz).2.2.2 rfl

end MathlibExtTest.Analysis.Fourier.ZTransformLinearSystem
