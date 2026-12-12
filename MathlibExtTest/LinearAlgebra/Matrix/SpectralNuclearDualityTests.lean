/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import MathlibExt.LinearAlgebra.Matrix.SpectralNuclearDuality

/-! # Tests for spectral-ball minimization and the Frobenius pairing -/

set_option autoImplicit false

namespace MathlibExt.LinearAlgebra.SpectralNuclearDuality

open scoped Matrix.Norms.L2Operator

-- Rectangular pairing checks both the orientation and the signs of the entries.
example : frobeniusPairing (!![2, 3] : Matrix (Fin 1) (Fin 2) ℝ) !![4, -1] = 5 := by
  norm_num [frobeniusPairing_eq_sum, Fin.sum_univ_two]

-- A nonzero row of a nonzero objective minimizes on the radius-zero ball only at zero.
example : ¬ ((!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) ∈
    spectralMinimizers (!![3, -4] : Matrix (Fin 1) (Fin 2) ℝ) 0) := by
  intro h
  have hz : (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) = 0 := by simpa using h
  have he := congrFun (congrFun hz 0) 0
  norm_num at he

-- For the zero objective, a norm bound alone suffices for minimality.
example (T : Matrix (Fin 1) (Fin 2) ℝ) :
    T ∈ spectralMinimizers (0 : Matrix (Fin 1) (Fin 2) ℝ) 1 ↔ ‖T‖ ≤ 1 := by
  simp

end MathlibExt.LinearAlgebra.SpectralNuclearDuality
