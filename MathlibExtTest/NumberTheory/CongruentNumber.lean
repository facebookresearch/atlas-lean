/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CongruentNumber
import Mathlib.Tactic.NormNum

/-!
# Tests for congruent numbers
-/

namespace MathlibExtTest.CongruentNumber

open WeierstrassCurve

/-- The $(3, 4, 5)$ triangle corresponds to the point $(12, 36)$ of $y^2 = x^3 - 36x$. -/
example : (congruentNumberCurve (6 : ℚ)).toAffine.Equation 12 36 := by
  rw [congruentNumberCurve_equation_iff]
  norm_num

/-- The criterion applied to the point $(25, 120)$ of $y^2 = x^3 - 49x$ shows that $7$ is
congruent. -/
example : IsCongruentNumber 7 := by
  rw [isCongruentNumber_iff_exists_equation (by norm_num)]
  refine ⟨25, 120, ?_, by norm_num⟩
  rw [congruentNumberCurve_equation_iff]
  norm_num

/-- The points with $y = 0$ do not witness congruence. -/
example (n : ℚ) : (congruentNumberCurve n).toAffine.Equation n 0 := by
  rw [congruentNumberCurve_equation_iff]
  ring

/-- $0$ is not a congruent number. -/
example : ¬ IsCongruentNumber 0 := by
  rintro ⟨a, b, c, ha, hb, -, -, hab⟩
  have : 0 < a * b / 2 := by positivity
  rw [hab, Nat.cast_zero] at this
  exact lt_irrefl 0 this

/-- The congruent number curve for a positive integer is elliptic. -/
example : (congruentNumberCurve ((5 : ℕ) : ℚ)).IsElliptic := inferInstance

end MathlibExtTest.CongruentNumber
