/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WignerMatrixReal

open MathlibExt.Probability.WignerMatrixMomentsWanted

-- The normalised Wigner matrix is symmetric.
example {Ω : Type*} (Z : ℕ → ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) (i j : Fin N) :
    wignerMatrixReal Z N ω i j = wignerMatrixReal Z N ω j i := by
  simp only [wignerMatrixReal, min_comm, max_comm]

-- Its entries are the array's entries divided by `√N`.
example {Ω : Type*} (Z : ℕ → ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) (i j : Fin N) (h : (i : ℕ) ≤ j) :
    wignerMatrixReal Z N ω i j = Z i j ω / Real.sqrt N := by
  simp only [wignerMatrixReal, min_eq_left h, max_eq_right h]
