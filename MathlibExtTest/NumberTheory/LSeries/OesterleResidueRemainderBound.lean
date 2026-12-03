/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleResidueRemainderBound

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterleResidueRemainderBound`. -/

namespace OesterleResidueRemainderBoundTest

open MetaMathlibExt.OesterleFundamentalIdentity

#check @norm_residueRemainder_le
#check @residueRemainder
#check @residueRemainderConst

/-- The point `1 + iη'` lies on the indented path. -/
example {η η' : ℝ} (h : 0 < η') : (1 : ℂ) + η' * Complex.I ∈ indentedPath η η' := by
  left; left
  refine ⟨by simp, by simp [abs_of_pos h]⟩

/-- At `s = 2`, with `d = 2`, `M = 3` and `Ψ = H = 1`, the integrand is
`2 · 3² · Γ(2)² · (2 - 1)^{-3} = 18`. -/
example : residueIntegrand 2 3 (fun _ => 1) (fun _ => 1) 2 = 18 := by
  have hG : Complex.Gamma 2 = 1 := by simp
  simp only [residueIntegrand, hG]
  norm_num

/-- With `Ψ = 0` the remainder integral vanishes. -/
example (d M η η' : ℝ) (H : ℂ → ℂ) : residueRemainder d M (fun _ => 0) H η η' = 0 := by
  simp [residueRemainder, residueIntegrand, RectilinearRectangle.indentedPathIntegral]

/-- With `Ψ = 0` the constant `c₃` vanishes. -/
example (M η η' : ℝ) : residueRemainderConst M (fun _ => 0) η η' = 0 := by
  simp [residueRemainderConst]

end OesterleResidueRemainderBoundTest
