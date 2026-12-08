/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.MvPolynomial.RealZeroAmalgamation
import Mathlib.Tactic.NormNum

namespace MathlibExt.Algebra.RealZeroAmalgamation

open MvPolynomial

-- No real-zero polynomial can vanish at the origin. In particular a monomial is not one.
example : ¬ IsRealZero (X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) := by
  intro h
  exact h.constantCoeff_ne_zero (by simp)

-- A nonzero constant coefficient is necessary, not sufficient: I is a nonreal root.
example : ¬ IsRealZero (1 + X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) ℝ) := by
  intro h
  have hi := h (fun _ ↦ 1) Complex.I (by simp [Complex.I_sq])
  simp at hi

-- The two polynomials agree on the shared block, but their slopes along the private
-- axes through the origin are different.
example : restrictShared 6 1 example61P = restrictShared 6 1 example61Q := example61_restrictShared

example : eval (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) example61P = 30 := by
  norm_num [eval_example61P_privateAxis]

example : eval (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) example61Q = 31 := by
  norm_num [eval_example61Q_privateAxis]

example : eval (Sum.elim (fun _ ↦ 0) (fun _ ↦ (-3/2))) example61P = 0 := by
  norm_num [eval_example61P_privateAxis]

example : eval (Sum.elim (fun _ ↦ 0) (fun _ ↦ (-3/2))) example61Q = -3/2 := by
  norm_num [eval_example61Q_privateAxis]

end MathlibExt.Algebra.RealZeroAmalgamation
