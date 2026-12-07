/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.MvPolynomial.Funext
import MathlibExt.Analysis.Calculus.ContDiffTaylorAlgebra
import Mathlib.Tactic.NormNum

/-! # Clients for the total-degree Taylor product -/

open scoped ContDiff
open ContDiffTaylor MvPolynomial

noncomputable section

namespace ContDiffTaylorTest

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private abbrev proj (i : Fin 2) : E₂ →L[ℝ] ℝ := EuclideanSpace.proj i

private def v : E₂ := WithLp.toLp 2 (fun i ↦ if i = 0 then 2 else 3)

/-- The constant term at every order is unchanged, including in dimension zero. -/
example (k : ℕ) : polynomial k (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (7 : ℝ)) 0 = C 7 :=
  polynomial_const k 7 0

private theorem eval_two_linear (L : E₂ →L[ℝ] ℝ) (w : E₂) :
    eval (fun i ↦ w i) (polynomial 2 L 0) = L w := by
  have h₂ : iteratedFDeriv ℝ 2 L 0 (fun _ ↦ w) = 0 := by
    rw [iteratedFDeriv_two_apply]
    have hf : fderiv ℝ (L : E₂ → ℝ) = fun _ ↦ L :=
      funext fun _ ↦ L.fderiv
    rw [hf]
    change ((fderiv ℝ (Function.const E₂ L) 0) w) w = 0
    simp
  rw [eval_polynomial]
  norm_num [Finset.sum_range_succ, h₂, L.fderiv]

private theorem polynomial_two_proj (i : Fin 2) : polynomial 2 (proj i) 0 = X i := by
  apply MvPolynomial.funext
  intro w
  let w' : E₂ := WithLp.toLp 2 w
  change eval (fun j ↦ w' j) (polynomial 2 (proj i) 0) = eval (fun j ↦ w' j) (X i)
  rw [eval_two_linear, eval_X]
  rfl

/-- The mixed term has multiplicity one after normalization: at `(2,3)` its degree-two
term is six, not twelve. -/
example : eval (fun i ↦ v i)
    (homogeneous 2 ((proj 0 : E₂ → ℝ) * (proj 1 : E₂ → ℝ)) 0) = 6 := by
  rw [homogeneous_mul (proj 0).contDiff (proj 1).contDiff]
  simp only [map_sum, map_mul, eval_homogeneous]
  simp [Finset.sum_range_succ, Nat.reduceSub]
  change fderiv ℝ (proj 0 : E₂ → ℝ) 0 v * fderiv ℝ (proj 1 : E₂ → ℝ) 0 v = 6
  rw [(proj 0).fderiv, (proj 1).fderiv]
  norm_num [v, EuclideanSpace.proj]

/-- Order two preserves the class of an actual bivariate mixed monomial. -/
example :
    Ideal.Quotient.mk (idealOfVars (Fin 2) ℝ ^ 3)
        (polynomial 2 ((proj 0 : E₂ → ℝ) * (proj 1 : E₂ → ℝ)) 0) =
      Ideal.Quotient.mk _ (X 0 * X 1) := by
  rw [mk_polynomial_mul (proj 0).contDiff (proj 1).contDiff,
    polynomial_two_proj 0, polynomial_two_proj 1, map_mul]

end ContDiffTaylorTest
