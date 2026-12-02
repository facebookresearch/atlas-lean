/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Euclidean.SymmedianPoint
import Mathlib.Tactic.NormNum

/-! Plain-import checks for the position and distance ratios of the symmedian point. -/

open Complex
open scoped ComplexConjugate

/-- In the right triangle with vertices `0, 1, I`, the symmedian point has real and imaginary
parts both `1/4`, its distances to the hypotenuse and the line from `I` to `0` satisfy the
side ratio, and it belongs to the reflected median through `1`. -/
example : ∃ K : ℂ, K = ⟨1 / 4, 1 / 4⟩ ∧
    (Metric.infDist K (affineSpan ℝ ({1, I} : Set ℂ) : Set ℂ) / ‖I - 1‖ =
      Metric.infDist K (affineSpan ℝ ({I, 0} : Set ℂ) : Set ℂ) / ‖(0 : ℂ) - I‖) ∧
    (∃ t : ℝ, K - 1 = t • (Submodule.reflection
      (ℝ ∙ (NormedSpace.normalize (I - 1) + NormedSpace.normalize ((0 : ℂ) - 1))))
      ((I - 1) + ((0 : ℂ) - 1))) := by
  have harea : (conj ((1 : ℂ) - 0) * (I - 0)).im ≠ 0 := by
    norm_num [mul_im, conj_re, conj_im]
  obtain ⟨K, hK, _, hRatio, _, _, hSymmB, _⟩ := symmedian_point 0 1 I harea
  refine ⟨K, ?_, hRatio.1, hSymmB⟩
  have hI : ‖I - 1‖ ^ 2 = (2 : ℝ) := by
    rw [Complex.sq_norm]
    norm_num [normSq_apply, sub_re, sub_im]
  rw [hK]
  apply Complex.ext <;>
    norm_num [hI, add_re, add_im, sub_re, sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
