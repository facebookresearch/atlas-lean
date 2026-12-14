/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.ColumnRowFactorization

open Matrix

-- Consumer with the original binders, over an arbitrary field and row index type.
example {K m n : Type*} [Field K] [Fintype n] (A : Matrix m n K) :
    ∃ (C : Matrix m (Fin A.rank) K) (R : Matrix (Fin A.rank) n K), A = C * R :=
  exists_eq_mul_of_rank A

-- Infinitely many rows: a matrix with rows indexed by `ℕ` and two columns.
example (A : Matrix ℕ (Fin 2) ℚ) :
    ∃ (C : Matrix ℕ (Fin A.rank) ℚ) (R : Matrix (Fin A.rank) (Fin 2) ℚ), A = C * R :=
  exists_eq_mul_of_rank A

-- A concrete rational matrix factors through its rank.
example : ∃ (C : Matrix (Fin 2) (Fin (!![(1 : ℚ), 2; 2, 4]).rank) ℚ)
    (R : Matrix (Fin (!![(1 : ℚ), 2; 2, 4]).rank) (Fin 2) ℚ), !![(1 : ℚ), 2; 2, 4] = C * R :=
  exists_eq_mul_of_rank _
