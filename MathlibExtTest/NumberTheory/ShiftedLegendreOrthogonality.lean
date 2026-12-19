/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedLegendreOrthogonality
import Mathlib.Tactic.NormNum

/-!
# Tests for shifted Legendre orthogonality

These examples apply `MetaMathlibExt.shiftedLegendre_orthogonality` to a nonconstant
lower-degree polynomial, a positive-index norm, equal positive indices, distinct positive
indices in both orders, and the zero-index boundary.

## References

F. Beukers, "A note on the irrationality of $\zeta(2)$ and $\zeta(3)$", *Bulletin of
the London Mathematical Society* 11 (1979), no. 3, pp. 268–272, p. 269
(https://doi.org/10.1112/blms/11.3.268); G. Szegő, *Orthogonal Polynomials*, 4th ed., American
Mathematical Society Colloquium Publications 23, 1975, §4.3, equation (4.3.3).
-/

set_option autoImplicit false

namespace MathlibExtTest.NumberTheory.ShiftedLegendreOrthogonality

open MeasureTheory Polynomial

example :
    ∫ x in (0 : ℝ)..1, ((shiftedLegendre 2).map (Int.castRingHom ℝ)).eval x * x = 0 := by
  simpa only [eval_X] using
    (MetaMathlibExt.shiftedLegendre_orthogonality 2).1 X (by simp)

example :
    ∫ x in (0 : ℝ)..1, ((shiftedLegendre 2).map (Int.castRingHom ℝ)).eval x ^ 2 = 1 / 5 := by
  convert (MetaMathlibExt.shiftedLegendre_orthogonality 2).2.1 using 1
  norm_num

example :
    ∫ x in (0 : ℝ)..1, ((shiftedLegendre 2).map (Int.castRingHom ℝ)).eval x *
      ((shiftedLegendre 2).map (Int.castRingHom ℝ)).eval x = 1 / 5 := by
  convert (MetaMathlibExt.shiftedLegendre_orthogonality 2).2.2 2 using 1
  norm_num

example :
    ∫ x in (0 : ℝ)..1, ((shiftedLegendre 1).map (Int.castRingHom ℝ)).eval x *
      ((shiftedLegendre 2).map (Int.castRingHom ℝ)).eval x = 0 := by
  simpa using (MetaMathlibExt.shiftedLegendre_orthogonality 2).2.2 1

example :
    ∫ x in (0 : ℝ)..1, ((shiftedLegendre 2).map (Int.castRingHom ℝ)).eval x *
      ((shiftedLegendre 1).map (Int.castRingHom ℝ)).eval x = 0 := by
  simpa using (MetaMathlibExt.shiftedLegendre_orthogonality 1).2.2 2

example :
    ∫ x in (0 : ℝ)..1, ((shiftedLegendre 0).map (Int.castRingHom ℝ)).eval x ^ 2 = 1 := by
  simpa using (MetaMathlibExt.shiftedLegendre_orthogonality 0).2.1

end MathlibExtTest.NumberTheory.ShiftedLegendreOrthogonality
