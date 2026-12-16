/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Muon
import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIterationTendstoPolarNewtonSchulzIterateOfCompactSvd

/-!
# Tests for the Muon optimizer

Checks of the momentum and of the iterates on concrete inputs: the momentum of the `2 × 3`
gradients `G t = t • A` for a rank-two `A`; the canonical polar factor of a positive multiple of
`A`, which has orthonormal rows; the first step, which leaves the weights unchanged since
`M₀ = 0`; two steps on these gradients; and a rank-one `2 × 2` momentum, whose polar factor is
`diag(1, 0)`, not an orthogonal matrix. The last checks read the uSCG form of the update and the
momentum convention of Pethick et al. off the main theorems on the same gradients.
-/

namespace CSLibExtTest.MachineLearning.Muon

open Matrix Cslib.MachineLearning.Muon

/-- A rank-two `2 × 3` matrix. -/
abbrev A : Matrix (Fin 2) (Fin 3) ℝ := !![2, 0, 0; 0, 3, 0]

/-- The gradients `G t = t • A`. -/
abbrev G : ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun t => (t : ℝ) • A

/-- With `β = 1/2`: `M₁ = A / 2` and `M₂ = A / 4 + A = (5/4) • A`. -/
example : momentum (1 / 2 : ℝ) G 1 = (1 / 2 : ℝ) • A ∧
    momentum (1 / 2 : ℝ) G 2 = (5 / 4 : ℝ) • A := by
  constructor <;>
  · simp only [momentum, G]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A]

/-- For `c > 0`, the canonical polar factor of `c • A` is `!![1, 0, 0; 0, 1, 0]`, from the compact
factorization `c • A = 1 * diagonal ![2 c, 3 c] * Vᵀ` with `V = !![1, 0; 0, 1; 0, 0]`. -/
theorem polarFactor_smul_A {c : ℝ} (hc : 0 < c) :
    (c • A).polarFactor = !![1, 0, 0; 0, 1, 0] := by
  let V : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
  have hA : c • A = (1 : Matrix (Fin 2) (Fin 2) ℝ) * diagonal ![2 * c, 3 * c] * Vᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, V, mul_comm]
  have hV : Vᵀ * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_three]
  have hpos : ∀ i, 0 < ![2 * c, 3 * c] i := by
    intro i
    fin_cases i <;> simp <;> linarith
  rw [hA, polarFactor_compact_svd 1 V _ (by simp) hV hpos]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [V]

/-- The first step leaves the weights unchanged: `M₀ = 0` and the polar factor of `0` is `0`. -/
example (η β : ℝ) (G : ℕ → Matrix (Fin 2) (Fin 3) ℝ) (W₀ : Matrix (Fin 2) (Fin 3) ℝ) :
    weight η β G W₀ 1 = W₀ := by
  simp [weight, momentum]

/-- Two steps with `β = 1/2` on the gradients `t • A`: `W₂ = W₀ - η • !![1, 0, 0; 0, 1, 0]`. -/
example (η : ℝ) (W₀ : Matrix (Fin 2) (Fin 3) ℝ) :
    weight η (1 / 2) G W₀ 2 = W₀ - η • !![1, 0, 0; 0, 1, 0] := by
  have h1 : momentum (1 / 2 : ℝ) G 1 = (1 / 2 : ℝ) • A := by
    simp only [momentum, G]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  rw [weight, weight, weight, h1, polarFactor_smul_A (by norm_num)]
  simp [momentum]

/-- A rank-one momentum: with `β = 0` and the gradient `diag(2, 0)`, the polar factor is
`diag(1, 0)`, and `W₂ = W₀ - η • diag(1, 0)`. -/
example (η : ℝ) (W₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    weight η 0 (fun _ => !![2, 0; 0, 0]) W₀ 2 = W₀ - η • !![1, 0; 0, 0] := by
  let u : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let d : Fin 1 → ℝ := ![2]
  have hu : uᵀ * u = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [u, Matrix.mul_apply]
  have hM : momentum (0 : ℝ) (fun _ => !![2, 0; 0, 0]) 1 = u * diagonal d * uᵀ := by
    simp only [momentum]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_diagonal, transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [u, d]
  have hP : (u * diagonal d * uᵀ).polarFactor = !![1, 0; 0, 0] := by
    rw [polarFactor_compact_svd u u d hu hu (fun i => by fin_cases i; norm_num [d])]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_one, transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [u]
  rw [weight, weight, weight, hM, hP]
  simp [momentum]

/-- The uSCG form of the second step on the gradients `t • A`, with `β = 1/2`, `λ = 1` and radius
`ρ = 2`: `W₂ = W₁ + (1/2) • (-2 • P(M₁))`. -/
example (W₀ : Matrix (Fin 2) (Fin 3) ℝ) :
    weight 1 (1 / 2) G W₀ 2 =
      weight 1 (1 / 2) G W₀ 1 + (1 / 2 : ℝ) • ((-2 : ℝ) • (momentum (1 / 2) G 1).polarFactor) :=
  (spectral_lmo_direction 1 (1 / 2) 2 one_pos ⟨by norm_num, by norm_num⟩ two_pos G W₀).2.2.1 1

/-- The momentum convention with `β = 1/2` and the constant gradients `A`: the momentum written as
`D₀ = 0`, `D_{k+1} = A + D_k / 2` is `D_k = (2 - 2 (1/2)^k) • A`, and `M₂ = (1/2) • D₂ = (3/4) • A`,
which is also what the recursion of `momentum` gives. -/
example : momentum (1 / 2 : ℝ) (fun _ => A) 2 = (3 / 4 : ℝ) • A := by
  let D : ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun k => (2 - 2 * (1 / 2 : ℝ) ^ k) • A
  have hD : ∀ k, D (k + 1) = A + (1 / 2 : ℝ) • D k := by
    intro k
    simp only [D, smul_smul]
    rw [← one_smul ℝ A, smul_smul, smul_smul, ← add_smul]
    congr 1
    ring
  have h := (pethick_momentum_convention 0 (1 / 2) (by norm_num) (fun _ => A) 0 D
    (by simp only [D, pow_zero, mul_one, sub_self, zero_smul]) hD).2.1 2
  rw [h]
  simp only [D, smul_smul]
  norm_num

end CSLibExtTest.MachineLearning.Muon
