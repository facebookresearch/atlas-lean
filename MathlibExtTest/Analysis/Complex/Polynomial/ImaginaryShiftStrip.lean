/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.Polynomial.ImaginaryShiftStrip
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ImaginaryShiftStripTest
open Polynomial

-- All roots are real at or beyond the exact threshold, including for a negative shift.
example (p : ℝ[X]) (hp : 0 < p.natDegree) (Δ h : ℝ) (hΔ : 0 ≤ Δ) (large : Δ ≤ |h|)
    (strip : ∀ w ∈ p.aroots ℂ, |w.im| ≤ Δ) (z : ℂ) (hz : z ∈ (p.imaginaryShiftAverage h).roots) :
    z.im = 0 := by
  have bound := imaginaryShiftAverage_strip p hp Δ h hΔ strip z hz
  have sqle := (sq_le_sq₀ hΔ (abs_nonneg h)).mpr large
  rw [sq_abs] at sqle
  simpa [max_eq_right (sub_nonpos.mpr sqle)] using bound

-- With Δ=5 and step -3 the output has a root at height 4, not just a root somewhere
-- in the original strip. At step 5 the two roots coalesce at zero.
example : let p : ℝ[X] := X ^ 2 + C 25
    (p.imaginaryShiftAverage (-3)).IsRoot (4 * Complex.I) ∧
      p.imaginaryShiftAverage 5 = X ^ 2 := by
  have a := (imaginaryShiftAverage_quadratic_sharp 5 (-3) (by norm_num)).2.1
  have b := (imaginaryShiftAverage_quadratic_sharp 5 5 (by norm_num)).2.1
  norm_num at a b ⊢
  constructor
  · rw [a]; norm_num [IsRoot.def, mul_pow, Complex.I_sq]
  · exact b

-- Without real coefficients a linear polynomial is unchanged by averaging the shifts.
-- Its nonreal zero therefore need not move at all.
example (h : ℝ) : let q : ℂ[X] := X - C Complex.I
    C (1 / 2 : ℂ) * (q.comp (X + C (h * Complex.I)) + q.comp (X - C (h * Complex.I))) = q ∧
      q.IsRoot Complex.I := by
  constructor
  · simp only [sub_comp, X_comp, C_comp]
    have two : (C (1 / 2 : ℂ) : ℂ[X]) * 2 = 1 := by
      rw [← map_ofNat C 2, ← map_mul]; norm_num
    linear_combination (X - C Complex.I) * two
  · simp [IsRoot.def]

end ImaginaryShiftStripTest
