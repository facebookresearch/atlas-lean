/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import MathlibExt.LinearAlgebra.Matrix.Factorizations.Schur

/-! # Schur's bound on the squared moduli of the eigenvalues -/

open Module Polynomial Matrix
open scoped ComplexInnerProductSpace

namespace LinearMap

private lemma gram_trace_re {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    (star M * M).trace.re = ∑ j, ∑ i, ‖M i j‖ ^ 2 := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.star_def,
    Complex.conj_mul', Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- **Schur's squared eigenvalue bound.**
Let $T$ be an endomorphism of a finite-dimensional complex inner product space and let
$(e_j)$ be any orthonormal basis. If $(\lambda_i)$ lists the eigenvalues with their algebraic
multiplicities, then $\sum_i |\lambda_i|^2\le\sum_j\|T e_j\|^2$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§8B, Exercise 10, p. 316](https://linear.axler.net/LADR4e.pdf#page=330), for a nonzero complex
inner product space. The zero-dimensional case is derived here. -/
public theorem sum_sq_norm_charpoly_roots_le {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Fintype ι] (T : End ℂ V)
    (b : OrthonormalBasis ι ℂ V) :
    (T.charpoly.roots.map (fun z => ‖z‖ ^ 2)).sum ≤ ∑ j, ‖T (b j)‖ ^ 2 := by
  classical
  let : LinearOrder ι := (Fintype.equivFin ι).linearOrder
  let A := toMatrix b.toBasis b.toBasis T
  obtain ⟨U, R, htri, hA⟩ := A.exists_unitaryGroup_isUpperTriangular
  have hchar : T.charpoly = R.charpoly := by
    rw [← charpoly_toMatrix T b.toBasis]; change A.charpoly = R.charpoly
    rw [hA, Matrix.charpoly_mul_comm, ← mul_assoc, Matrix.UnitaryGroup.star_mul_self, one_mul]
  have hroots : R.charpoly.roots = Finset.univ.val.map (fun i => R i i) := by
    rw [R.charpoly_of_isUpperTriangular htri]
    convert! roots_multiset_prod_X_sub_C (Finset.univ.val.map (fun i => R i i)) using 2
    rw [Multiset.map_map]; rfl
  have hgram : (star A * A).trace = (star R * R).trace := by
    let c := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U
    change A = c R at hA
    rw [hA, ← map_star, ← map_mul]
    change ((U : Matrix ι ι ℂ) * _ * star (U : Matrix ι ι ℂ)).trace = _
    rw [Matrix.trace_mul_cycle, Matrix.UnitaryGroup.star_mul_self, one_mul]
  calc
    _ = ∑ j, ‖R j j‖ ^ 2 := by rw [hchar, hroots, Multiset.map_map]; rfl
    _ ≤ ∑ j, ∑ i, ‖R i j‖ ^ 2 := Finset.sum_le_sum fun j _ =>
      Finset.single_le_sum (fun i _ => sq_nonneg ‖R i j‖) (Finset.mem_univ j)
    _ = ∑ j, ∑ i, ‖A i j‖ ^ 2 := by rw [← gram_trace_re, ← gram_trace_re, hgram]
    _ = _ := by
      apply Finset.sum_congr rfl; intro j _
      simpa only [A, toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.coe_toBasis, OrthonormalBasis.repr_apply_apply] using
          b.sum_sq_norm_inner_right (T (b j))

end LinearMap
