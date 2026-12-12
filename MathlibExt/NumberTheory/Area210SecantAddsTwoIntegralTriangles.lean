/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.NormNum

/-! # The area-210 secant construction -/

namespace MetaMathlibExt
open WeierstrassCurve.Affine

/-- **Adding the points of two integral right triangles of area 210.**
The area-$210$ triangles $(35,12,37)$ and $(21,20,29)$ give distinct points on
$y^2=x^3-210^2x$. Their secant's third intersection is $(240,-1800)$, so their group sum
is $(240,1800)$, yielding the new rational triangle $(15/2,56,113/2)$ of the same area.

Source: K. Conrad, [*The congruent number problem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/congnumber.pdf),
Example 4.6, pp. 6–7, and Figure 4, p. 8. The explicit secant equation is derived here. -/
public theorem area_210_secant_adds_two_integral_triangles :
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(210 ^ 2), 0⟩
    let triangle (x y : ℚ) := ((x ^ 2 - 210 ^ 2) / y, 420 * x / y, (x ^ 2 + 210 ^ 2) / y)
    let line (x : ℚ) := 45 * x - 12600
    ∃ (hP : W.Nonsingular 1260 44100) (hQ : W.Nonsingular 525 11025)
        (hS : W.Nonsingular 240 1800),
      Point.some 1260 44100 hP + Point.some 525 11025 hQ = Point.some 240 1800 hS ∧
      line 1260 = 44100 ∧ line 525 = 11025 ∧ line 240 = -1800 ∧
      triangle 1260 44100 = (35, 12, 37) ∧ triangle 525 11025 = (21, 20, 29) ∧
      triangle 240 1800 = (15 / 2, 56, 113 / 2) ∧
      (15 / 2 : ℚ) ^ 2 + 56 ^ 2 = (113 / 2) ^ 2 ∧ (15 / 2 : ℚ) * 56 / 2 = 210 := by
  let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,-(210^2),0⟩
  have P : W.Nonsingular 1260 44100 := by rw [nonsingular_iff,equation_iff]; decide +kernel
  have Q : W.Nonsingular 525 11025 := by rw [nonsingular_iff,equation_iff]; decide +kernel
  have S : W.Nonsingular 240 1800 := by rw [nonsingular_iff,equation_iff]; decide +kernel
  refine ⟨P,Q,S,?_,by decide +kernel⟩
  rw [Point.add_of_X_ne (by decide : (1260:ℚ) ≠ 525),Point.some.injEq]; decide +kernel

end MetaMathlibExt
