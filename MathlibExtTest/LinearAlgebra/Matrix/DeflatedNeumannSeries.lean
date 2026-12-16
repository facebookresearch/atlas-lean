/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.DeflatedNeumannSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Tests for the deflated Neumann series: the matrix `[[2/3, 1/3], [1/3, 2/3]]` with its
stationary unit vector `(1/√2, 1/√2)` worked out exactly (deflation, invertibility, the sum
`∑_{t ≥ 1} Ã^t = (I - Ã)⁻¹ - I`), and the swap matrix `[[0, 1], [1, 0]]`, whose eigenvalue `-1`
makes the deflated series diverge, so the dominance hypothesis cannot be dropped. -/

@[expose] public section

open Matrix Finset

namespace MathlibExtTest.LinearAlgebra.Matrix.DeflatedNeumannSeries

/-- The symmetric matrix `[[2/3, 1/3], [1/3, 2/3]]`, with eigenvalues `1` and `1/3`. -/
noncomputable def A : Matrix (Fin 2) (Fin 2) ℝ := !![2 / 3, 1 / 3; 1 / 3, 2 / 3]

/-- The unit vector `(1/√2, 1/√2)`. -/
noncomputable def ψ : Fin 2 → ℝ := ![(√2)⁻¹, (√2)⁻¹]

theorem sqrt_two_inv_mul_self : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt zero_le_two, one_div]

theorem A_isHermitian : A.IsHermitian := by
  rw [isHermitian_iff_isSymm]
  refine IsSymm.ext fun x y => ?_
  fin_cases x <;> fin_cases y <;> rfl

/-- `ψ` is a unit eigenvector of `A` for a simple dominant eigenvalue `1`: an eigenvector
`(a, b)` has `a + b = μ (a + b)` and `(a - b) / 3 = μ (a - b)`. -/
theorem isSimpleDominantUnitEigenvector_A : IsSimpleDominantUnitEigenvector A ψ where
  dotProduct_self_eq_one := by
    norm_num [ψ, dotProduct, Fin.sum_univ_two, sqrt_two_inv_mul_self]
  mulVec_eq_self := by
    ext x
    fin_cases x <;>
    · simp [A, ψ, mulVec, dotProduct, Fin.sum_univ_two]
      ring
  eq_smul_or_abs_lt_one μ v hv hv0 := by
    have h0 : 2 / 3 * v 0 + 3⁻¹ * v 1 = μ * v 0 := by
      simpa [A, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 0
    have h1 : 3⁻¹ * v 0 + 2 / 3 * v 1 = μ * v 1 := by
      simpa [A, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 1
    by_cases hab : v 0 + v 1 = 0
    · right
      have hv1 : v 1 = -v 0 := by linarith
      have hv0' : v 0 ≠ 0 := fun h => hv0 (funext fun i => by fin_cases i <;> simp [h, hv1])
      have hμ : μ = 1 / 3 := by
        rw [hv1] at h0
        apply mul_right_cancel₀ hv0'
        linarith
      rw [hμ]
      norm_num [abs_of_pos]
    · left
      have hμ : μ = 1 := by
        apply mul_right_cancel₀ hab
        linarith
      subst hμ
      have hv1 : v 1 = v 0 := by linarith
      refine ⟨v 0 * √2, funext fun i => ?_⟩
      fin_cases i <;> simp [ψ, hv1]

/-- `Ã = A - ψ ψᵀ = (1/6) [[1, -1], [-1, 1]]`. -/
theorem deflation_A : deflation A ψ = !![1 / 6, -(1 / 6); -(1 / 6), 1 / 6] := by
  ext x y
  fin_cases x <;> fin_cases y <;>
  · simp [deflation_apply, A, ψ, sqrt_two_inv_mul_self]
    norm_num

/-- **The deflated series of `A`.** `∑_{t ≥ 1} Ã^t = (I - Ã)⁻¹ - I = (1/4) [[1, -1], [-1, 1]]`,
which is `(λ₁ / (1 - λ₁)) ψ₁ ψ₁ᵀ` for `λ₁ = 1/3` and `ψ₁ = (1/√2, -1/√2)`. -/
theorem tsum_deflation_A :
    ∑' t : ℕ, deflation A ψ ^ (t + 1) = !![1 / 4, -(1 / 4); -(1 / 4), 1 / 4] := by
  rw [isSimpleDominantUnitEigenvector_A.tsum_pow_succ_deflation A_isHermitian,
    sub_eq_iff_eq_add]
  apply inv_eq_right_inv
  rw [deflation_A]
  ext x y
  fin_cases x <;> fin_cases y <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

example : IsUnit (1 - deflation A ψ).det :=
  isSimpleDominantUnitEigenvector_A.isUnit_one_sub_deflation A_isHermitian

example : spectralRadius ℂ ((deflation A ψ).map ((↑) : ℝ → ℂ)) < 1 :=
  isSimpleDominantUnitEigenvector_A.spectralRadius_map_ofReal_deflation_lt_one A_isHermitian

/-- The eigenvector `(1, -1)` of `Ã` has eigenvalue `1/3 ∈ (-1, 1)`. -/
example : |(1 / 3 : ℝ)| < 1 := by
  refine isSimpleDominantUnitEigenvector_A.abs_lt_one_of_mulVec_deflation A_isHermitian ?_
    (v := ![1, -1]) (fun h => by simpa using congrFun h 0)
  rw [deflation_A]
  ext x
  fin_cases x <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]

/-- **The dominance hypothesis is needed.** The swap matrix `B = [[0, 1], [1, 0]]` fixes the unit
vector `ψ` but also has the eigenvalue `-1`; its deflation satisfies `B̃² = -B̃`, so
`B̃^{t+1} = (-1)^t B̃` and the series `∑_{t ≥ 1} B̃^t` diverges. -/
example :
    ¬ Summable fun t : ℕ => deflation (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ψ ^ (t + 1) := by
  set D := deflation (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ψ with hD
  have hDe : D = !![-(1 / 2), 1 / 2; 1 / 2, -(1 / 2)] := by
    rw [hD]
    ext x y
    fin_cases x <;> fin_cases y <;> norm_num [deflation_apply, ψ, sqrt_two_inv_mul_self]
  have hsq : D * D = -D := by
    rw [hDe]
    ext x y
    fin_cases x <;> fin_cases y <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hpow (t : ℕ) : D ^ (t + 1) = (-1 : ℝ) ^ t • D := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, ih, smul_mul_assoc, hsq, smul_neg, pow_succ, mul_neg_one, neg_smul]
  intro hs
  have h00 : Summable fun t : ℕ => (D ^ (t + 1)) 0 0 :=
    Pi.summable.1 (Pi.summable.1 hs 0) 0
  have hconst : (fun t : ℕ => |(D ^ (t + 1)) 0 0|) = fun _ => 1 / 2 := by
    funext t
    rw [hpow, Matrix.smul_apply, hDe]
    simp
  have habs := (continuous_abs.tendsto 0).comp h00.tendsto_atTop_zero
  rw [Function.comp_def, hconst, abs_zero] at habs
  exact absurd (tendsto_nhds_unique tendsto_const_nhds habs) (by norm_num)

end MathlibExtTest.LinearAlgebra.Matrix.DeflatedNeumannSeries
