/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.MetzlerPerronSimplex

/-! Tests for the normalized linear flow of an irreducible Metzler matrix, on the all-ones
`2 × 2` matrix, whose Perron root is `2` with left Perron vector `(1, 1)`: the left eigenvectors
in the simplex, the spectral bound, and the limits of the continuous- and discrete-time flows;
and for the eigenvalue and support-irreducibility lemmas it uses. -/

open Filter Topology
open scoped Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.MetzlerPerronSimplex

open MetaMathlibExt.Matrix

private theorem ones_pos : ∀ i j, 0 < (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp

private theorem ones_irr :
    IsSupportIrreducible (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) :=
  .of_forall_ne_zero fun i j _ => (ones_pos i j).ne'

private theorem ones_left :
    (![1, 1] : Fin 2 → ℝ) ᵥ* (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) = (2 : ℝ) • ![1, 1] := by
  ext i
  fin_cases i <;> simp [Matrix.vecMul, dotProduct] <;> norm_num

private theorem ones_vec_pos : ∀ i, 0 < (![1, 1] : Fin 2 → ℝ) i := by
  intro i
  fin_cases i <;> norm_num

private theorem half_eq : (∑ i, (![1, 1] : Fin 2 → ℝ) i)⁻¹ • (![1, 1] : Fin 2 → ℝ) =
    ![1 / 2, 1 / 2] := by
  ext i
  fin_cases i <;> norm_num

/-- A left eigenvector of the all-ones matrix in the simplex has eigenvalue `2` and is
`(1/2, 1/2)`. -/
example {x : Fin 2 → ℝ} {μ : ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1)
    (hxW : x ᵥ* (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) = μ • x) :
    μ = 2 ∧ x = ![1 / 2, 1 / 2] := by
  obtain ⟨h1, h2⟩ := ones_irr.eq_of_vecMul_eq_smul
    (fun i j _ => (ones_pos i j).le) ones_vec_pos ones_left hx0 hx1 hxW
  exact ⟨h1, h2.trans half_eq⟩

/-- The Perron root `2` of the all-ones matrix is its spectral radius. -/
example : ((2 : ℝ) : ℂ) ∈ spectrum ℂ ((!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).map
      (algebraMap ℝ ℂ)) ∧
    ∀ μ ∈ spectrum ℂ ((!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)),
      ‖μ‖ ≤ 2 := by
  have hA : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos fun i j => (ones_pos i j).le]
    exact fun i j => ⟨1, one_pos, by simpa using ones_pos i j⟩
  exact norm_le_of_mem_spectrum_of_vecMul_eq_smul hA ones_vec_pos ones_left

/-- Every solution of the normalized flow of the all-ones matrix started in the simplex tends to
`(1/2, 1/2)`. -/
example {x : ℝ → Fin 2 → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivAt x
      (x t ᵥ* (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) -
        (∑ k, (x t ᵥ* (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)) k) • x t) t)
    (hx0 : ∀ i, 0 ≤ x 0 i) (hx1 : ∑ i, x 0 i = 1) :
    Tendsto x atTop (𝓝 ![1 / 2, 1 / 2]) := by
  have h := ones_irr.tendsto_of_hasDerivAt_vecMul_sub
    (fun i j _ => (ones_pos i j).le) ones_vec_pos ones_left hx hx0 hx1
  rwa [half_eq] at h

/-- The total mass of a solution of the normalized flow stays `1`. -/
example {W : Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (x t ᵥ* W - (∑ k, (x t ᵥ* W) k) • x t) t)
    (hx1 : ∑ i, x 0 i = 1) : ∑ i, x 5 i = 1 :=
  sum_eq_one_of_hasDerivAt_vecMul_sub hx hx1 (by norm_num)

/-- Every orbit of the normalized map of the all-ones matrix started in the simplex tends to
`(1/2, 1/2)`. -/
example {x : ℕ → Fin 2 → ℝ}
    (hx : ∀ n, x (n + 1) =
      (∑ k, (x n ᵥ* (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)) k)⁻¹ •
        (x n ᵥ* (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)))
    (hx0 : ∀ i, 0 ≤ x 0 i) (hx1 : ∑ i, x 0 i = 1) :
    Tendsto x atTop (𝓝 ![1 / 2, 1 / 2]) := by
  have h := tendsto_of_eq_inv_sum_smul_vecMul ones_pos ones_vec_pos ones_left hx hx0 hx1
  rwa [half_eq] at h

/-- A right and a left eigenvector with nonzero dot product share their eigenvalue: `(0, 1)` is a
left eigenvector of `!![1, 1; 0, 2]` for `2`, so any eigenvalue of the right eigenvector `(1, 1)`
is `2`. -/
example {s : ℝ}
    (h : (!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 1] = s • ![1, 1]) : s = 2 :=
  eigenvalue_eq_of_dotProduct_ne_zero (u := ![0, 1]) (by simp [dotProduct]) h
    (by ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct])

/-- Support irreducibility passes to the transpose. -/
example : IsSupportIrreducible (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).transpose :=
  ones_irr.transpose

end MathlibExtTest.LinearAlgebra.Matrix.MetzlerPerronSimplex
