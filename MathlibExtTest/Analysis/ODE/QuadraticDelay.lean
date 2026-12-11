/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.QuadraticDelay
import Mathlib.Tactic.NormNum

open Complex

-- At frequency one the cosine numerator is zero. The signed phase is -π/2, not zero.
example : (⟨0, 2, 1, 0⟩ : QuadraticDelay).phase 1 = -(Real.pi / 2) := by
  change Complex.arg _ = _
  convert Complex.arg_neg_I using 2 <;> norm_num [Complex.ext_iff]

-- The principal-phase term is negative, so the first physical delay has index one.
example : (⟨0, 2, 1, 0⟩ : QuadraticDelay).characteristic (3 * Real.pi / 2) I = 0 := by
  let q : QuadraticDelay := ⟨0, 2, 1, 0⟩
  have hp : q.phase 1 = -(Real.pi / 2) := by
    change Complex.arg _ = _
    convert Complex.arg_neg_I using 2 <;> norm_num [Complex.ext_iff]
  have := (q.imaginaryRoot_iff (ω := 1) (τ := 3 * Real.pi / 2) zero_lt_one (by positivity)
    (by norm_num [q])).mpr ⟨by norm_num [q, QuadraticDelay.frequencyPoly], 1, by rw [hp]; norm_num; ring⟩
  simpa [q] using this
