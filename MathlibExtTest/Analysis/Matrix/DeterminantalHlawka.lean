/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.DeterminantalHlawka
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Matrix
open scoped ComplexOrder MatrixOrder

namespace DeterminantalHlawkaTest

-- In order two the determinant is quadratic, so the two sides agree even without positivity.
example (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    (A + B).det + (A + C).det + (B + C).det = (A + B + C).det + A.det + B.det + C.det := by
  simp only [det_fin_two, Matrix.add_apply]; ring

private def outer (v : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ := of fun i j ↦ v i * star (v j)

-- Each summand is singular and the first two do not commute. Every pair sum is singular,
-- but the three Gram vectors form a basis, giving strict inequality 0 < 1.
example :
    let A := outer ![1, 0, 0]
    let B := outer ![1, Complex.I, 0]
    let C := outer ![0, 0, 1]
    A * B ≠ B * A ∧
      ((A + B).det.re + (A + C).det.re + (B + C).det.re = 0) ∧
      ((A + B + C).det.re + A.det.re + B.det.re + C.det.re = 1) ∧
      (A + B).det.re + (A + C).det.re + (B + C).det.re ≤
        (A + B + C).det.re + A.det.re + B.det.re + C.det.re := by
  intro A B C
  refine ⟨?_, ?_, ?_, (posSemidef_vecMulVec_self_star _).det_hlawka
    (posSemidef_vecMulVec_self_star _) (posSemidef_vecMulVec_self_star _)⟩
  · intro h
    have e := congrArg (fun T : Matrix (Fin 3) (Fin 3) ℂ ↦ (T 0 1).im) h
    norm_num [A, B, outer, Matrix.mul_apply, Fin.sum_univ_three,
      Complex.star_def] at e
  · norm_num [A, B, C, outer, det_fin_three, Matrix.add_apply, Complex.star_def]
  · norm_num [A, B, C, outer, det_fin_three, Matrix.add_apply, Complex.star_def]

end DeterminantalHlawkaTest
