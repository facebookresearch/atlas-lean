/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Invariant-subspace compression of transition matrices

The weighted compression represents a transition matrix on an invariant space of membership
vectors. See Lange et al., *CellRank for directed single-cell fate mapping*, Nature Methods 19
(2022), 159–170, Methods, DOI: 10.1038/s41592-021-01346-6.
-/

@[expose] public section

namespace Matrix

/-- Weighted compression of a real square matrix `P` to the columns of `χ`, with weight matrix
`D`. This uses the nonsingular matrix inverse, which is zero when the Gram matrix is singular. -/
noncomputable def invariantCompression {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (P D : Matrix ι ι ℝ) (χ : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  (χᵀ * D * χ)⁻¹ * (χᵀ * D * P * χ)

section InvariantCompression

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
variable {P D : Matrix ι ι ℝ} {χ : Matrix ι κ ℝ} {Λ : Matrix κ κ ℝ}

/-- If `D` is positive definite and `χ` has full column rank (its `mulVec` map is
injective), the weighted compression of `P` equals its restriction matrix `Λ`
whenever `P * χ = χ * Λ`. In particular the result then does not depend on `D`.
Positive diagonal weights are a special case. -/
theorem invariantCompression_eq_of_mul_eq (hD : D.PosDef) (hχ : Function.Injective χ.mulVec)
    (hInv : P * χ = χ * Λ) : invariantCompression P D χ = Λ := by
  have hg : (χᵀ * D * χ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hD.conjTranspose_mul_mul_same hχ
  have hdet : IsUnit (χᵀ * D * χ).det := (isUnit_iff_isUnit_det _).mp hg.isUnit
  have hn : χᵀ * D * P * χ = (χᵀ * D * χ) * Λ := by
    rw [Matrix.mul_assoc (χᵀ * D) P χ, hInv, ← Matrix.mul_assoc]
  rw [invariantCompression, hn, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet, one_mul]

private theorem mul_eq_mul_invariantCompression (hD : D.PosDef)
    (hχ : Function.Injective χ.mulVec) (hInv : P * χ = χ * Λ) :
    P * χ = χ * invariantCompression P D χ := by
  rw [invariantCompression_eq_of_mul_eq hD hχ hInv, hInv]

/-- Propagating a row vector by `P` for `t` steps and then projecting through `χ` is the same
as projecting first and propagating by the weighted compression. The identity holds for any
row vector, under exact invariance, full column rank, and positive definite weights. -/
theorem vecMul_pow_invariantCompression [DecidableEq ι] (hD : D.PosDef)
    (hχ : Function.Injective χ.mulVec) (hInv : P * χ = χ * Λ) (ρ : ι → ℝ) (t : ℕ) :
    (ρ ᵥ* (P ^ t)) ᵥ* χ = (ρ ᵥ* χ) ᵥ* (invariantCompression P D χ ^ t) := by
  have hp : P ^ t * χ = χ * Λ ^ t := by
    induction t with
    | zero => simp
    | succ t ih =>
      calc
        P ^ (t + 1) * χ = P ^ t * (P * χ) := by rw [pow_succ, Matrix.mul_assoc]
        _ = (P ^ t * χ) * Λ := by rw [hInv, Matrix.mul_assoc]
        _ = χ * Λ ^ (t + 1) := by rw [ih, Matrix.mul_assoc, pow_succ]
  rw [vecMul_vecMul, vecMul_vecMul, hp, invariantCompression_eq_of_mul_eq hD hχ hInv]

/-- The compression preserves and reflects the real eigenvector equation via `χ` on the
invariant column space. Full column rank ensures that a nonzero coarse vector lifts to a
nonzero fine vector. -/
theorem invariantCompression_mulVec_eq_smul_iff (hD : D.PosDef)
    (hχ : Function.Injective χ.mulVec) (hInv : P * χ = χ * Λ) (a : ℝ) (x : κ → ℝ) :
    invariantCompression P D χ *ᵥ x = a • x ↔ P *ᵥ (χ *ᵥ x) = a • (χ *ᵥ x) := by
  rw [mulVec_mulVec, mul_eq_mul_invariantCompression hD hχ hInv, ← mulVec_mulVec,
    ← mulVec_smul]
  exact hχ.eq_iff.symm

/-- The weighted compression has row sums one when `P` is row-stochastic and the
membership matrix `χ` is a partition of unity (`χ *ᵥ 1 = 1`). Exact invariance and
full column rank let us cancel `χ` from the equation for the all-ones vector. -/
theorem invariantCompression_mulVec_one [DecidableEq ι] (hD : D.PosDef)
    (hχ : Function.Injective χ.mulVec) (hInv : P * χ = χ * Λ) (hP : P ∈ rowStochastic ℝ ι)
    (hχ₁ : χ *ᵥ 1 = 1) : invariantCompression P D χ *ᵥ 1 = 1 := by
  apply hχ
  rw [mulVec_mulVec, ← mul_eq_mul_invariantCompression hD hχ hInv, ← mulVec_mulVec,
    hχ₁, one_vecMul_of_mem_rowStochastic hP]

/-- Under the row-sum hypotheses, entrywise nonnegativity of the compression suffices for it
to be row-stochastic. Row sums alone do not assert nonnegativity. -/
theorem invariantCompression_mem_rowStochastic [DecidableEq ι] (hD : D.PosDef)
    (hχ : Function.Injective χ.mulVec) (hInv : P * χ = χ * Λ) (hP : P ∈ rowStochastic ℝ ι)
    (hχ₁ : χ *ᵥ 1 = 1) (hnonneg : ∀ i j, 0 ≤ invariantCompression P D χ i j) :
    invariantCompression P D χ ∈ rowStochastic ℝ κ :=
  mem_rowStochastic.mpr ⟨hnonneg, invariantCompression_mulVec_one hD hχ hInv hP hχ₁⟩

end InvariantCompression

end Matrix
