/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleNonSmoothPart

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterleNonSmoothPart`. -/

namespace OesterleNonSmoothPartTest

open MetaMathlibExt.OesterleFundamentalIdentity
open scoped LSeries.notation

#check @MetaMathlibExt.OesterleFundamentalIdentity.lSeries_sub_partialEuler_eq_lSeries_nonSmooth

-- With cutoff `3`, `4 = 2²` has all its prime factors strictly below `3`.
private theorem four_mem_smoothNumbers_three : 4 ∈ Nat.smoothNumbers 3 := by
  rw [Nat.mem_smoothNumbers']
  intro p hp hdvd
  have h := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases p <;> revert hp hdvd <;> decide

-- The cutoff is strict: the prime `3` is not `3`-smooth.
private theorem three_not_mem_smoothNumbers_three : 3 ∉ Nat.smoothNumbers 3 := by
  rw [Nat.mem_smoothNumbers']
  intro h
  exact lt_irrefl 3 (h 3 Nat.prime_three dvd_rfl)

/-- `smoothPart 3` keeps the value at `4`, although `4 ≥ 3`. -/
example : smoothPart 3 (fun _ => (1 : ℂ)) 4 = 1 := by
  simp only [smoothPart, four_mem_smoothNumbers_three, ↓reduceIte]

/-- `smoothPart 3` kills the value at the prime `3`. -/
example : smoothPart 3 (fun _ => (1 : ℂ)) 3 = 0 := by
  simp only [smoothPart, three_not_mem_smoothNumbers_three, ↓reduceIte]

/-- `smoothPart_convolution` at `4`: the three ordered factor pairs `(1, 4)`, `(2, 2)`, `(4, 1)`
are all `3`-smooth, so the convolution of the cut constant function with itself is `3` there. -/
example :
    ((smoothPart 3 fun _ => (1 : ℂ)) ⍟ (smoothPart 3 fun _ => (1 : ℂ))) 4 = 3 := by
  rw [← smoothPart_convolution]
  simp only [smoothPart, four_mem_smoothNumbers_three, ↓reduceIte, LSeries.convolution_def,
    mul_one, Finset.sum_const, nsmul_eq_mul]
  have hc : (Nat.divisorsAntidiagonal 4).card = 3 := by decide
  rw [hc]
  norm_num

end OesterleNonSmoothPartTest
