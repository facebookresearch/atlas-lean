/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.Polynomial.GraceHeawood
import Mathlib.Tactic.Ring

namespace GraceHeawoodTest
open Polynomial

-- At degree two the radius is zero, so the critical point must be the actual midpoint.
example (p : ℂ[X]) (a b : ℂ) (deg : p.natDegree = 2) (ha : p.IsRoot a) (hb : p.IsRoot b)
    (ne : a ≠ b) : (a + b) / 2 ∈ p.derivative.roots := by
  obtain ⟨w, hw, close⟩ := grace_heawood p a b deg.ge ha hb ne
  have eq : w = (a + b) / 2 := by
    apply sub_eq_zero.mp
    simpa [deg, Real.cot_eq_cos_div_sin] using close
  rwa [← eq]

-- For the zeros -1 and 1 of this quartic the allowed radius is 1. Its only critical point
-- is i, at distance exactly 1, not in the open disk and not on the real segment.
example : let p : ℂ[X] := (X - C Complex.I) ^ 4 - C ((1 - Complex.I) ^ 4)
    p.IsRoot (-1) ∧ p.IsRoot 1 ∧ p.derivative.roots = 3 • {Complex.I} ∧
      ‖Complex.I - ((-1 : ℂ) + 1) / 2‖ = ‖(-1 : ℂ) - 1‖ / 2 * Real.cot (Real.pi / 4) := by
  let p : ℂ[X] := (X - C Complex.I) ^ 4 - C ((1 - Complex.I) ^ 4)
  have der : p.derivative = C 4 * (X - C Complex.I) ^ 3 := by
    simp [p, derivative_pow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [IsRoot.def]; ring_nf; simp
  · simp [IsRoot.def]
  · change p.derivative.roots = _; rw [der, roots_C_mul _ (by norm_num : (4 : ℂ) ≠ 0),
      roots_pow, roots_X_sub_C]
  · norm_num [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]

end GraceHeawoodTest
