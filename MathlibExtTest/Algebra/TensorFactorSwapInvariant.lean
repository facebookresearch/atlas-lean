/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.TensorFactorSwapInvariant

/-! # Tests for the factor-swap invariant -/

open MathlibExt.Algebra.TensorInvariantPolynomialFourFourEightAMR108Problem0007Wanted

-- Distinct evaluations rule out every scalar polynomial, not just zero.
example (c : ℂ) : factorSwapInvariant ≠ MvPolynomial.C c := by
  obtain ⟨x, y, h⟩ := factorSwapInvariant_nonconstant
  intro heq
  simp [heq] at h

-- A scalar multiple of the identity is not used in place of the tensor product action:
-- an elementary row addition changes one slice coordinate by the corresponding source row.
example (T : Fin 4 × Fin 4 × Fin 8 → ℂ) (j : Fin 4) (k : Fin 8) :
    tensorAction (Matrix.SpecialLinearGroup.transvection (show (0 : Fin 4) ≠ 1 by decide) 1) 1 1 T
        (0, j, k) = T (0, j, k) + T (1, j, k) := by
  classical
  simp [tensorAction, Matrix.SpecialLinearGroup.transvection, Matrix.transvection, Matrix.one_apply,
    Matrix.single_apply, add_mul, Finset.sum_add_distrib]
