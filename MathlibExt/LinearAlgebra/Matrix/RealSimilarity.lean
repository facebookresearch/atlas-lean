/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Similarity over the complex numbers descends to the reals

If two real square matrices `A` and `B` satisfy `A P = P B` for an invertible complex matrix
`P`, write `P = U + i V` with `U` and `V` real. Then `A U = U B` and `A V = V B`, and the
polynomial `t ↦ det (U + t V)` is not identically zero, since its value at `i` is `det P`.
It has a real point `t` where it does not vanish, and `U + t V` is then an invertible real
matrix intertwining `A` and `B`.
-/

@[expose] public section

namespace WantedExt.LinearAlgebra.RealJordanFormWanted

open Polynomial

/-- **Real descent of similarity.** Two real square matrices that are similar after
extending scalars to `ℂ` are already similar over `ℝ`.

Source: J. Labute, *The real Jordan canonical form and the rational canonical form*, MATH 251,
[Corollary 1, p. 2](https://math.mcgill.ca/labute/courses/251.04/jordan3.pdf#page=2), for
descent of similarity from complex to real matrices. The determinant-pencil proof is derived
here. -/
public theorem real_similarity_of_complex_similarity {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (h : ∃ P : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      A.map Complex.ofRealHom * P.val = P.val * B.map Complex.ofRealHom) :
    ∃ P : (Matrix (Fin n) (Fin n) ℝ)ˣ, A * P.val = P.val * B := by
  obtain ⟨P, hP⟩ := h
  set U : Matrix (Fin n) (Fin n) ℝ := P.val.map Complex.re
  set V : Matrix (Fin n) (Fin n) ℝ := P.val.map Complex.im
  -- The real and imaginary parts of `P` both intertwine `A` and `B`.
  have hre : A * U = U * B := by
    ext i j
    have := congrArg Complex.re (congrFun (congrFun hP i) j)
    simpa [U, Matrix.mul_apply, Complex.re_sum] using this
  have him : A * V = V * B := by
    ext i j
    have := congrArg Complex.im (congrFun (congrFun hP i) j)
    simpa [V, Matrix.mul_apply, Complex.im_sum] using this
  -- The polynomial `t ↦ det (U + t V)`.
  set p : ℝ[X] := (U.map C + (Polynomial.X : ℝ[X]) • V.map C).det with hp_def
  have heval : ∀ t : ℝ, p.eval t = (U + t • V).det := by
    intro t
    rw [show p.eval t = Polynomial.evalRingHom t p from rfl, hp_def, RingHom.map_det]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.mapMatrix_apply, coe_evalRingHom, eval_add, eval_mul, eval_X, eval_C]
  have hI : aeval Complex.I p = P.val.det := by
    rw [show aeval Complex.I p = (aeval Complex.I : ℝ[X] →ₐ[ℝ] ℂ).toRingHom p from rfl, hp_def,
      RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul, aeval_X, aeval_C,
      Complex.coe_algebraMap, U, V]
    rw [mul_comm]
    exact Complex.re_add_im _
  have hp : p ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hI
    exact ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit).ne_zero hI.symm
  -- A polynomial over the infinite field `ℝ` that is not zero has a non-root.
  obtain ⟨t, ht⟩ : ∃ t : ℝ, p.eval t ≠ 0 := by
    by_contra! hcon
    exact hp (Polynomial.funext fun r => by simpa using hcon r)
  have hQ : IsUnit (U + t • V) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (heval t ▸ ht))
  refine ⟨hQ.unit, ?_⟩
  simp only [IsUnit.unit_spec, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    hre, him]

end WantedExt.LinearAlgebra.RealJordanFormWanted
