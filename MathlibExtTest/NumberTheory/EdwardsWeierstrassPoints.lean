/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EdwardsWeierstrassPoints
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

#print axioms TwistedEdwardsCurve.edwards_weierstrass_equiv
#print axioms TwistedEdwardsCurve.edwards_weierstrass_equiv_zero_one
#print axioms TwistedEdwardsCurve.edwards_weierstrass_equiv_zero_neg_one
#print axioms TwistedEdwardsCurve.edwards_weierstrass_equiv_of_ne_zero

namespace TwistedEdwardsCurve

private lemma not_isSquare_neg_one : ¬ IsSquare (-1 : ℚ) := by
  rintro ⟨r, hr⟩; nlinarith [sq_nonneg r]

/-- Over `ℚ` with `d = -1`, the point `(0, 1)` goes to infinity. -/
example : edwards_weierstrass_equiv (-1 : ℚ) not_isSquare_neg_one ⟨(0, 1), by norm_num⟩ = none :=
  edwards_weierstrass_equiv_zero_one _ _

/-- Over `ℚ` with `d = -1`, the point `(0, -1)` goes to `(0, 0)`. -/
example : (edwards_weierstrass_equiv (-1 : ℚ) not_isSquare_neg_one
    ⟨(0, -1), by norm_num⟩).map Subtype.val = some (0, 0) := by
  rw [edwards_weierstrass_equiv_zero_neg_one]; norm_num

/-- Over `ℚ` with `d = -1`, the point `(1, 0)` goes to `(2, -4)`, and back. -/
example : (edwards_weierstrass_equiv (-1 : ℚ) not_isSquare_neg_one
    ⟨(1, 0), by norm_num⟩).map Subtype.val = some (2, -4) := by
  rw [edwards_weierstrass_equiv_of_ne_zero _ _ _ (by norm_num)]; norm_num

example (p : {p : ℚ × ℚ // p.1 ^ 2 + p.2 ^ 2 = 1 + (-1) * p.1 ^ 2 * p.2 ^ 2}) :
    (edwards_weierstrass_equiv (-1 : ℚ) not_isSquare_neg_one).symm
      (edwards_weierstrass_equiv (-1 : ℚ) not_isSquare_neg_one p) = p :=
  Equiv.symm_apply_apply _ _

end TwistedEdwardsCurve
