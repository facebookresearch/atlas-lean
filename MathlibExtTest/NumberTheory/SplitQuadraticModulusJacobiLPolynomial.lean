/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SplitQuadraticModulusJacobiLPolynomial

open MetaMathlibExt Polynomial

example {K : Type*} [Field K] [Fintype K] (χ φ : MulChar K ℂ) (h : χ ≠ 1) :
    let e := (monicEquivDegreeLT (R := K) 3).trans (degreeLTEquiv (K) 3).toEquiv
    letI := Fintype.ofEquiv (Fin 3 → K) e.symm
    (∑ A : {P : K[X] // P.Monic ∧ P.natDegree = 3}, χ (A.val.eval 0) * φ (A.val.eval 1))
      = 0 := by
  simpa using split_quadratic_modulus_jacobi_l_polynomial χ φ (Or.inl h) 3
