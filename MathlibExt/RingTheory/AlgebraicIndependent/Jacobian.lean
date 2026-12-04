/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import MathlibExt.Algebra.MvPolynomial.RegularFunction
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import MathlibExt.Algebra.MvPolynomial.PDerivAeval

/-!
# Algebraic independence from a nonvanishing Jacobian

The proof comes from this repository's formalization of Yang, Yu and Zhu's paper *Nonrational
varieties with unirational parametrizations of coprime degrees* (arXiv:2508.03623v2),
`FormalizedPapers/AlgebraicGeometry/YangYuZhu/CoprimeCubicFamily/Construction.lean`.
-/

public section

open MvPolynomial
open scoped Matrix

namespace AlgebraicIndependent

/-- Over a characteristic-zero domain, a square family of multivariate polynomials is
algebraically independent if its Jacobian determinant evaluates to a nonzero value at some
point. The Jacobian has components as rows and variables as columns. -/
theorem of_eval_jacobian_det_ne_zero {K ι : Type*} [CommRing K] [IsDomain K] [CharZero K]
    [Fintype ι] [DecidableEq ι] (P : RegularFunction K ι ι) (x : ι → K)
    (hj : eval x P.Jacobian.det ≠ 0) : AlgebraicIndependent K P := by
  let J := P.Jacobianᵀ
  have hJ : J.det ≠ 0 := by
    change P.Jacobianᵀ.det ≠ 0
    rw [Matrix.det_transpose]
    intro h
    exact hj (by simp [h])
  have hzero (q : MvPolynomial ι K) (h : aeval P q = 0) :
      ∀ i, aeval P (pderiv i q) = 0 := by
    have hj0 : J *ᵥ (fun i => aeval P (pderiv i q)) = 0 := by
      funext j
      have hh := congrArg (pderiv j) h
      rw [pderiv_aeval, map_zero] at hh
      simpa only [Matrix.mulVec, dotProduct, J, Matrix.transpose_apply,
        RegularFunction.Jacobian_apply, mul_comm, Pi.zero_apply] using hh
    exact congrFun (Matrix.mulVec_injective_of_det_ne_zero hJ
      (hj0.trans (Matrix.mulVec_zero J).symm))
  rw [algebraicIndependent_iff]
  suffices ∀ n (q : MvPolynomial ι K), q.totalDegree = n → aeval P q = 0 → q = 0 by
    intro q hq
    exact this q.totalDegree q rfl hq
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hdeg hq
    have hp : ∀ i, pderiv i q = 0 := by
      intro i
      by_contra hi
      have hl := totalDegree_pderiv_lt q i hi
      rw [hdeg] at hl
      exact hi (ih _ hl _ rfl (hzero q hq i))
    rw [(pderiv_all_eq_zero_iff q).mp hp] at hq ⊢
    simpa using hq

end AlgebraicIndependent
