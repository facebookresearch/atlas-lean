/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Polynomial.FoldedWronskian
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

open Polynomial

example {F : Type*} [Field F] (γ : Fˣ) (f : Fin 0 → F[X]) : foldedWronskian γ f = 1 := by
  exact Matrix.det_fin_zero

-- The two rows are (1,X) and (1,γX); the fold must not forget the row exponent.
example {F : Type*} [Field F] (γ : Fˣ) :
    foldedWronskian γ ![(1 : F[X]), X] = (C (γ : F) - 1) * X := by
  let A : Matrix (Fin 2) (Fin 2) F[X] := Matrix.of fun i j =>
    (![(1 : F[X]), X] j).comp (C ((γ : F) ^ (i : ℕ)) * X)
  exact (Matrix.det_fin_two A).trans (by simp [A, sub_mul])
