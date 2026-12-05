/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionalAnalysis.BilinearIntConvolution
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis.FunctionalAnalysis
open scoped BoundedContinuousFunction

namespace MathlibExtTest.Analysis.FunctionalAnalysis.BilinearIntConvolution

private noncomputable def kernel (k : ℤ) : ℝ := if k = 2 then 3 else 0

private theorem kernel_summable : Summable fun k => ‖kernel k‖ :=
  (hasSum_single (f := fun k => ‖kernel k‖) 2 (fun k hk => by simp [kernel, hk])).summable

private noncomputable def impulse : ℤ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n => if n = 1 then 5 else 0) 5 (fun n => by
      by_cases hn : n = 1 <;> norm_num [hn, Real.norm_eq_abs])

-- The kernel at index 2 shifts a nonconstant input at index 1 to output index 3.
example : bilinearIntConvolution (ContinuousLinearMap.mul ℝ ℝ) kernel kernel_summable impulse 3 =
    15 := by
  rw [bilinearIntConvolution_apply, tsum_eq_single (2 : ℤ)]
  · change (if (2 : ℤ) = 2 then (3 : ℝ) else 0) * (if (3 : ℤ) - 2 = 1 then 5 else 0) = 15
    norm_num
  · intro k hk
    simp [kernel, hk]

example : bilinearIntConvolution (ContinuousLinearMap.mul ℝ ℝ) kernel kernel_summable impulse 1 =
    0 := by
  rw [bilinearIntConvolution_apply, tsum_eq_single (2 : ℤ)]
  · change (if (2 : ℤ) = 2 then (3 : ℝ) else 0) * (if (1 : ℤ) - 2 = 1 then 5 else 0) = 0
    norm_num
  · intro k hk
    simp [kernel, hk]

-- A scalar kernel acts on a genuinely vector-valued input, with the kernel first.
example : bilinearIntConvolution (ContinuousLinearMap.lsmul ℝ ℝ) kernel kernel_summable
    (BoundedContinuousFunction.const ℤ ((2 : ℝ), (-1 : ℝ))) 0 = (6, -3) := by
  rw [bilinearIntConvolution_apply, tsum_eq_single (2 : ℤ)]
  · rw [ContinuousLinearMap.lsmul_apply]
    change (3 : ℝ) • ((2 : ℝ), (-1 : ℝ)) = ((6 : ℝ), (-3 : ℝ))
    ext <;> norm_num [smul_eq_mul]
  · intro k hk
    simp [kernel, hk]

example :
    ‖bilinearIntConvolution (ContinuousLinearMap.mul ℝ ℝ) kernel kernel_summable‖ ≤ 3 := by
  have hk : (∑' k, ‖kernel k‖) = 3 := by
    rw [tsum_eq_single (2 : ℤ)]
    · norm_num [kernel, Real.norm_eq_abs]
    · intro k hk
      simp [kernel, hk]
  rw [← one_mul (3 : ℝ)]
  refine (norm_bilinearIntConvolution_le _ _ _).trans ?_
  rw [hk]
  exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) (by norm_num)

end MathlibExtTest.Analysis.FunctionalAnalysis.BilinearIntConvolution
