/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.LowerBound

/-! # The finite grid instance: client checks

End to end on a concrete grid (top `3`, step `1/2`, two steps, bottom `2`): the instance
satisfies the anonymous constraint at every price `x > 1`, its excess revenue is at least
`θ (Φ(2) - Φ(3))` with the explicit factor `θ`, and the potential estimates hold. -/

open MeasureTheory Set Real
open MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

namespace MathlibExtTest.SequentialAnonymousGap.LowerBound

example : ∀ x : ℝ, 1 < x → 1 - (x ^ 2)⁻¹ ≤ triProd (gridInstance 3 (1 / 2) 2) x :=
  fun _ hx => gridInstance_feasible (by norm_num) (by norm_num) hx

example : gridTheta 2 3 (1 / 2) * (potential 2 - potential 3) ≤
    excess (gridInstance 3 (1 / 2) 2) :=
  gridInstance_excess_ge ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ (by norm_num)

example : potential 2 - potential 3 ≤ exp (-Q 3) * ((Rgap 2 - Rgap 3) - (Q 2 - Q 3)) :=
  potential_sub_le (by norm_num) (by norm_num)

example : potential 4 ≤ 4 / 4 := potential_le_four_div (by norm_num)

example : ∫ t in Ioi 1, integrand t ≤ 3 := gapIntegral_le_three

end MathlibExtTest.SequentialAnonymousGap.LowerBound
