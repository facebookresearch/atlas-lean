/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import MathlibExt.Analysis.InnerProductSpace.CourantFischer

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Rayleigh quotient residual bound

For a finite Hermitian complex matrix and a unit vector, the product of the distances
from its Rayleigh quotient to the endpoints of an open eigenvalue-free interval containing
it is bounded by the squared Euclidean norm of the residual.

## References

* Yousef Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition, SIAM, 2011,
  §3.2.2, Lemma 3.2 and its proof, p. 62.
  <https://www-users.cse.umn.edu/~saad/eig_book_2ndEd.pdf>
-/

public section

open scoped InnerProductSpace Matrix
open MathlibExt.Analysis.InnerProductSpace.CourantFischer (rayleighForm)
open WithLp

namespace Matrix.IsHermitian

/-- **Residual bound on an eigenvalue-free interval around a Rayleigh quotient.**
Let `A` be a Hermitian complex matrix indexed by a finite type with decidable equality,
let `u` be a unit vector, let `ρ` be its Rayleigh form (its Rayleigh quotient at unit norm),
and let `r = A u - ρ • u` be its residual. If `ρ` belongs to the open real interval `(α, β)`
and no eigenvalue of `A` lies in `(α, β)`, then `(β - ρ) * (ρ - α) ≤ ‖r‖ ^ 2`,
where the norm is Euclidean. The endpoints may be eigenvalues.

Source: Yousef Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition,
SIAM, 2011, §3.2.2, Lemma 3.2, p. 62. -/
theorem rayleigh_residual_gap {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (u : EuclideanSpace ℂ n) (hu : ‖u‖ = 1)
    (α β : ℝ) :
    let T : Module.End ℂ (EuclideanSpace ℂ n) := A.toEuclideanLin
    let ρ := rayleighForm T u
    let r := T u - (ρ : ℂ) • u
    ρ ∈ Set.Ioo α β → (∀ t ∈ Set.Ioo α β, ¬ T.HasEigenvalue (t : ℂ)) →
      (β - ρ) * (ρ - α) ≤ ‖r‖ ^ 2 := by
  intro T ρ r hρ hgap
  let V := hA.eigenvectorUnitary
  let U : Matrix n n ℂ := ↑(star V)
  let D : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  -- The inverse unitary carries the action of `A` to that of the real diagonal `D`.
  have hdiag : U * A = D * U := by
    calc
      U * A = U * (V * D * U) := by
        congr 1
        exact hA.spectral_theorem.trans (Unitary.conjStarAlgAut_apply V D)
      _ = D * U := by
        rw [← mul_assoc, ← mul_assoc,
          show U * (V : Matrix n n ℂ) = 1 from Unitary.coe_star_mul_self V, one_mul]
  have hinner (x y : EuclideanSpace ℂ n) :
      ⟪U.toEuclideanLin x, U.toEuclideanLin y⟫_ℂ = ⟪x, y⟫_ℂ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, star_mulVec]
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose,
      Unitary.coe_star_mul_self (star V), vecMul_one, dotProduct_comm]
  have hcoords (t : ℝ) (i : n) :
      (U.toEuclideanLin (T u - (t : ℂ) • u)) i =
        ((hA.eigenvalues i - t : ℝ) : ℂ) • (U.toEuclideanLin u) i := by
    have htransport : U.toEuclideanLin (T u) = D.toEuclideanLin (U.toEuclideanLin u) := by
      change toLp 2 (U *ᵥ (A *ᵥ ofLp u)) = toLp 2 (D *ᵥ (U *ᵥ ofLp u))
      rw [mulVec_mulVec, mulVec_mulVec, hdiag]
    rw [map_sub, map_smul, htransport]
    simp only [PiLp.sub_apply, PiLp.smul_apply, toLpLin_apply, ofLp_toLp, D, mulVec_diagonal,
      Function.comp_apply, smul_eq_mul, Complex.ofReal_sub, sub_mul]
    rfl
  have hout (i : n) : hA.eigenvalues i ≤ α ∨ β ≤ hA.eigenvalues i := by
    by_contra! hi
    have he : T.HasEigenvalue (hA.eigenvalues i : ℂ) := by
      apply Module.End.HasEigenvalue.of_mem_spectrum
      change algebraMap ℝ ℂ (hA.eigenvalues i) ∈ spectrum ℂ (A.toLpLin 2 2)
      rw [spectrum_toLpLin, spectrum.algebraMap_mem_iff ℂ]
      exact hA.eigenvalues_mem_spectrum_real i
    exact hgap _ hi he
  have hnonneg : 0 ≤ RCLike.re ⟪T u - (α : ℂ) • u, T u - (β : ℂ) • u⟫_ℂ := by
    rw [← hinner, PiLp.inner_apply, map_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [hcoords, hcoords, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
    change 0 ≤ Complex.re ((↑(hA.eigenvalues i - α) : ℂ) *
      ((↑(hA.eigenvalues i - β) : ℂ) * (↑(‖(U.toEuclideanLin u) i‖ ^ 2) : ℂ)))
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hprod : 0 ≤ (hA.eigenvalues i - α) * (hA.eigenvalues i - β) := by
      rcases hout i with hi | hi
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hi)
          (sub_nonpos.mpr (hi.trans (hρ.1.trans hρ.2).le))
      · exact mul_nonneg (sub_nonneg.mpr ((hρ.1.trans hρ.2).le.trans hi)) (sub_nonneg.mpr hi)
    rw [← mul_assoc]
    exact mul_nonneg hprod (sq_nonneg _)
  -- In the original basis both mixed terms with the residual vanish.
  have huinner : ⟪u, u⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hu]
  have hT : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  have horth : ⟪r, u⟫_ℂ = 0 := by
    change ⟪T u - (ρ : ℂ) • u, u⟫_ℂ = 0
    rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, huinner, mul_one,
      show (ρ : ℂ) = ⟪T u, u⟫_ℂ from hT.coe_re_inner_apply_self u, sub_self]
  have hcross : ⟪u, r⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  have hshift (t : ℝ) : T u - (t : ℂ) • u = r + ((ρ - t : ℝ) : ℂ) • u := by
    simp only [r, Complex.ofReal_sub, sub_smul]
    abel
  rw [hshift α, hshift β] at hnonneg
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, horth, hcross,
    huinner, Complex.conj_ofReal, mul_zero, add_zero, zero_add, mul_one,
    ← Complex.ofReal_mul, map_add, ← norm_sq_eq_re_inner] at hnonneg
  change 0 ≤ ‖r‖ ^ 2 + Complex.re (↑((ρ - β) * (ρ - α)) : ℂ) at hnonneg
  rw [Complex.ofReal_re] at hnonneg
  linarith only [hnonneg]

end Matrix.IsHermitian
