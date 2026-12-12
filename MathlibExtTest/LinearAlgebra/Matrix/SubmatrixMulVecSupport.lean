/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SubmatrixMulVecSupport

/-! # Tests for restriction of matrix-vector multiplication -/

-- A nonzero negative coordinate survives restriction, even with a repeated row map.
example (S : Matrix Unit Bool ℤ) :
    (S.submatrix (fun _ : Bool => ()) (Subtype.val : ({true} : Set Bool) → Bool)).mulVec
        ((fun j : Bool => if j then (-3 : ℤ) else 0) ∘ Subtype.val) =
      S.mulVec (fun j => if j then -3 else 0) ∘ (fun _ : Bool => ()) := by
  apply S.submatrix_mulVec_of_support_subset
  intro j hj
  cases j <;> simp_all [Function.mem_support]

-- Without the support hypothesis, discarding a column can change the product.
example :
    ((fun _ _ : Unit => (1 : ℤ)) : Matrix Unit Unit ℤ).mulVec (fun _ => 1) ≠
      ((((fun _ _ : Unit => (1 : ℤ)) : Matrix Unit Unit ℤ).submatrix id
        (Subtype.val : (∅ : Set Unit) → Unit)).mulVec (fun _ => 1)) := by
  intro h
  have hh := congrFun h ()
  simp [Matrix.mulVec, dotProduct, Matrix.submatrix] at hh
