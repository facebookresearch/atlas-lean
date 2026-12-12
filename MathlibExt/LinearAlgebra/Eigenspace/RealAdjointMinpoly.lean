/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring

/-! # Eigenvalues and minimal polynomial of taking the real adjoint -/

open Module LinearMap Polynomial Matrix

namespace LinearMap

/-- **Eigenvalues and minimal polynomial of the real adjoint map.**
Let $V$ be a nonzero finite-dimensional real inner product space, and let $A$ send an endomorphism
of $V$ to its adjoint. If $\dim V=1$, the sole eigenvalue of $A$ is $1$ and its minimal
polynomial is $X-1$. If $\dim V\ge2$, its eigenvalues are $1$ and $-1$ and its minimal polynomial
is $X^2-1$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§7A, Exercise 13(a,b), p. 240](https://linear.axler.net/LADR4e.pdf#page=254), for real spaces
under the [chapter assumptions, p. 227](https://linear.axler.net/LADR4e.pdf#page=241).
The dimension-dependent formulas are derived here. -/
public theorem minpoly_and_hasEigenvalue_adjoint {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] :
    let A : End ℝ (End ℝ V) := LinearMap.adjoint.toLinearMap
    minpoly ℝ A = (if finrank ℝ V = 1 then X - 1 else X ^ 2 - 1) ∧
      ∀ μ : ℝ, A.HasEigenvalue μ ↔ μ = 1 ∨ (2 ≤ finrank ℝ V ∧ μ = -1) := by
  classical
  intro A
  let e := toMatrixOrthonormal (stdOrthonormalBasis ℝ V)
  have hd : 0 < finrank ℝ V := finrank_pos
  suffices hp : minpoly ℝ A = (if finrank ℝ V = 1 then X - 1 else X ^ 2 - 1) by
    refine ⟨hp, fun μ => ?_⟩
    rw [End.hasEigenvalue_iff_isRoot, hp]
    by_cases h : finrank ℝ V = 1
    · simp [h, Polynomial.IsRoot, sub_eq_zero]
    · have hn : 2 ≤ finrank ℝ V := by omega
      simp only [ite_eq_right h, Polynomial.IsRoot, eval_sub, eval_pow, eval_X, eval_one,
        sub_eq_zero, hn, true_and]
      exact sq_eq_one_iff
  by_cases h : finrank ℝ V = 1
  · rw [ite_eq_left h]
    have : Subsingleton (Fin (finrank ℝ V)) := by rw [h]; infer_instance
    have ha : A = 1 := by
      ext1 S
      change star S = S
      apply e.injective
      change e (star S) = e S
      rw [map_star]; ext i j; rw [Subsingleton.elim i j]; rfl
    simp [ha]
  · rw [ite_eq_right h]
    let i : Fin (finrank ℝ V) := ⟨0, hd⟩
    let j : Fin (finrank ℝ V) := ⟨1, by omega⟩
    have hij : i ≠ j := by intro he; have := congrArg Fin.val he; contradiction
    -- A nonzero skew operator on the first two coordinates witnesses the negative eigenvalue.
    let m := Matrix.single i j (1 : ℝ)
    let S := e.symm (m - star m)
    have hS : e S = m - star m := e.apply_symm_apply _
    have hn : S ≠ 0 := by
      intro hz
      rw [hz, map_zero] at hS
      have entry := congrFun (congrFun hS i) j
      simp [m, Matrix.single, Matrix.star_apply, hij, hij.symm] at entry
    have hm : A.HasEigenvalue (-1) := by
      apply End.hasEigenvalue_of_hasEigenvector (x := S)
      refine End.hasEigenvector_iff.mpr ⟨?_, hn⟩
      rw [End.mem_eigenspace_iff]
      change star S = (-1 : ℝ) • S
      rw [neg_one_smul]; apply e.injective
      change e (star S) = e (-S)
      rw [map_star, map_neg, hS, star_sub, star_star, neg_sub]
    have ho : A.HasEigenvalue 1 := by
      apply End.hasEigenvalue_of_hasEigenvector (x := (1 : End ℝ V))
      refine End.hasEigenvector_iff.mpr ⟨End.mem_eigenspace_iff.mpr ?_, one_ne_zero⟩
      change star (1 : End ℝ V) = (1 : ℝ) • 1; simp
    have hann : A ^ 2 = 1 := by ext1 T; exact adjoint_adjoint T
    have upper : minpoly ℝ A ∣ X ^ 2 - 1 := minpoly.dvd ℝ A (by simp [hann])
    have factor : (X - C (1 : ℝ)) * (X - C (-1 : ℝ)) = X ^ 2 - 1 := by simp; ring
    have cop := Polynomial.isCoprime_X_sub_C_of_isUnit_sub (a := (1 : ℝ)) (b := -1) (by norm_num)
    have lower : X ^ 2 - 1 ∣ minpoly ℝ A := by
      rw [← factor]
      exact cop.mul_dvd (dvd_iff_isRoot.mpr (End.hasEigenvalue_iff_isRoot.mp ho))
        (dvd_iff_isRoot.mpr (End.hasEigenvalue_iff_isRoot.mp hm))
    apply eq_of_monic_of_associated (minpoly.monic (LinearMap.isIntegral A)) _
      (associated_of_dvd_dvd upper lower)
    rw [← factor]; exact (monic_X_sub_C _).mul (monic_X_sub_C _)

end LinearMap
