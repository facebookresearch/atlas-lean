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

Weighted compression represents a matrix on a smaller set of coordinates. With positive
definite weights `D` and a full-column-rank membership matrix `χ`, it gives the exact
restriction when `P * χ = χ * Λ`. Under the same conditions on `D` and `χ`, unit row sums of
`P` and `χ` suffice for unit row sums of the compression, without invariance.

## References

* S. Kube and M. Weber, *A coarse graining method for the identification of transition rates
  between molecular conformations*, J. Chem. Phys. 126 (2007), 024103,
  https://doi.org/10.1063/1.2404953 (PCCA+ coarse propagation).
* B. Reuter, M. Weber, K. Fackeldey, S. Röblitz and M. E. Garcia, *Generalized Markov State
  Modeling Method for Nonequilibrium Biomolecular Dynamics*, J. Chem. Theory Comput. 14
  (2018), 3579–3594, https://doi.org/10.1021/acs.jctc.8b00079 (generalized coarse graining).
* B. Reuter, K. Fackeldey and M. Weber, *Generalized Markov modeling of nonreversible
  molecular kinetics*, J. Chem. Phys. 150 (2019), 174103,
  https://doi.org/10.1063/1.5064530 (nonreversible G-PCCA).
* M. Lange et al., *CellRank for directed single-cell fate mapping*, Nature Methods 19
  (2022), 159–170, https://doi.org/10.1038/s41592-021-01346-6, Methods, “Projecting the
  transition matrix” and “Properties of the invariant subspace projection”.
-/

@[expose] public section

namespace Matrix

/-- For a real square matrix `P`, a weight matrix `D` of the same size, and a rectangular
matrix `χ` with the same row indices, the weighted compression is
`(χᵀ * D * χ)⁻¹ * (χᵀ * D * P * χ)`. The square matrix `χᵀ * D * χ` is the weighted Gram
matrix. The nonsingular inverse convention makes the compression zero if this Gram matrix
is singular. -/
noncomputable def invariantCompression {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (P D : Matrix ι ι ℝ) (χ : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  (χᵀ * D * χ)⁻¹ * (χᵀ * D * P * χ)

section InvariantCompression

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
variable {P D : Matrix ι ι ℝ} {χ : Matrix ι κ ℝ} {Λ : Matrix κ κ ℝ}

private theorem invariantCompression_gram_det_isUnit (hD : D.PosDef)
    (hχ : Function.Injective χ.mulVec) : IsUnit (χᵀ * D * χ).det := by
  have hg : (χᵀ * D * χ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hD.conjTranspose_mul_mul_same hχ
  exact (isUnit_iff_isUnit_det _).mp hg.isUnit

/-- For finite real matrices, if `D` is positive definite and `χ` has full column rank
(its `mulVec` map is injective), the weighted compression of `P` equals `Λ` whenever
`P * χ = χ * Λ`. Thus the result then does not depend on `D`. Positive diagonal weights
are a special case. -/
theorem invariantCompression_eq_of_mul_eq (hD : D.PosDef) (hχ : Function.Injective χ.mulVec)
    (hInv : P * χ = χ * Λ) : invariantCompression P D χ = Λ := by
  have hn : χᵀ * D * P * χ = (χᵀ * D * χ) * Λ := by
    rw [Matrix.mul_assoc (χᵀ * D) P χ, hInv, ← Matrix.mul_assoc]
  rw [invariantCompression, hn, ← Matrix.mul_assoc,
    nonsing_inv_mul _ (invariantCompression_gram_det_isUnit hD hχ), one_mul]

private theorem mul_eq_mul_invariantCompression (hD : D.PosDef)
    (hχ : Function.Injective χ.mulVec) (hInv : P * χ = χ * Λ) :
    P * χ = χ * invariantCompression P D χ := by
  rw [invariantCompression_eq_of_mul_eq hD hχ hInv, hInv]

/-- Let `P`, `D`, and `χ` be finite real matrices with `D` positive definite, `χ` of full
column rank (injective `mulVec`), and `P * χ = χ * Λ`. For any row vector `ρ` and any natural
number `t`, propagating by `P ^ t` and then multiplying by `χ` gives the same row vector as
multiplying by `χ` first and then propagating by the `t`-th power of the weighted compression. -/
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

/-- Let `P`, `D`, and `χ` be finite real matrices with `D` positive definite, `χ` of full
column rank (injective `mulVec`), and `P * χ = χ * Λ`. Write `P_c` for the weighted
compression. For any real `a` and any column vector `x`, `P_c *ᵥ x = a • x` if and only if
`P *ᵥ (χ *ᵥ x) = a • (χ *ᵥ x)`. Full column rank ensures that a nonzero `x` lifts to a
nonzero vector on the invariant column space. -/
theorem invariantCompression_mulVec_eq_smul_iff (hD : D.PosDef)
    (hχ : Function.Injective χ.mulVec) (hInv : P * χ = χ * Λ) (a : ℝ) (x : κ → ℝ) :
    invariantCompression P D χ *ᵥ x = a • x ↔ P *ᵥ (χ *ᵥ x) = a • (χ *ᵥ x) := by
  rw [mulVec_mulVec, mul_eq_mul_invariantCompression hD hχ hInv, ← mulVec_mulVec,
    ← mulVec_smul]
  exact hχ.eq_iff.symm

/-- Let `P`, `D`, and `χ` be finite real matrices with `D` positive definite and `χ` of full
column rank (injective `mulVec`). If `P *ᵥ 1 = 1` and `χ *ᵥ 1 = 1`, with `1` denoting the
all-ones vector of the matching size, the weighted compression also has row sums one.
This does not require an invariant column space or entrywise nonnegativity of `P`. -/
theorem invariantCompression_mulVec_one (hD : D.PosDef) (hχ : Function.Injective χ.mulVec)
    (hP : P *ᵥ 1 = 1) (hχ₁ : χ *ᵥ 1 = 1) : invariantCompression P D χ *ᵥ 1 = 1 := by
  calc
    invariantCompression P D χ *ᵥ 1 =
        (χᵀ * D * χ)⁻¹ *ᵥ ((χᵀ * D * P * χ) *ᵥ 1) := by
          rw [invariantCompression, mulVec_mulVec]
    _ = (χᵀ * D * χ)⁻¹ *ᵥ ((χᵀ * D * χ) *ᵥ 1) := by
          simp only [← mulVec_mulVec, hχ₁, hP]
    _ = 1 := by
          rw [mulVec_mulVec, nonsing_inv_mul _ (invariantCompression_gram_det_isUnit hD hχ),
            one_mulVec]

/-- Let `P`, `D`, and `χ` be finite real matrices with `D` positive definite and `χ` of full
column rank (injective `mulVec`). If `P *ᵥ 1 = 1`, `χ *ᵥ 1 = 1` (where `1` is the all-ones
vector of the matching size), and the weighted compression is entrywise nonnegative, then
the compression is row-stochastic. Neither invariance nor entrywise nonnegativity of `P`
is required. -/
theorem invariantCompression_mem_rowStochastic (hD : D.PosDef) (hχ : Function.Injective χ.mulVec)
    (hP : P *ᵥ 1 = 1) (hχ₁ : χ *ᵥ 1 = 1)
    (hnonneg : ∀ i j, 0 ≤ invariantCompression P D χ i j) :
    invariantCompression P D χ ∈ rowStochastic ℝ κ :=
  mem_rowStochastic.mpr ⟨hnonneg, invariantCompression_mulVec_one hD hχ hP hχ₁⟩

end InvariantCompression

end Matrix
