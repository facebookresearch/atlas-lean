/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Facts

/-! # The functions `R`, `Q` and the potential: client checks

End to end: `R' = x Q'`, Facts 2 and 3 at concrete points, one step of Lemma 4, the potential
bounded by `C* - 2`, and every positive level of `R` attained. -/

open MeasureTheory Set Real
open MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

namespace MathlibExtTest.SequentialAnonymousGap.Facts

example : HasDerivAt Rgap (dRgap 2) 2 ∧ HasDerivAt Q (dRgap 2 / 2) 2 :=
  ⟨hasDerivAt_Rgap (by norm_num), hasDerivAt_Qgap (by norm_num)⟩

example : (1 - 1 / 2) * (exp (Rgap 2 - Rgap 3) - 1) ≤ (Rgap 2 - Rgap 3) - (Q 2 - Q 3) :=
  fact_two (by norm_num) (by norm_num)

example : exp (Q 2 - Q 3) - 1 ≤ (exp (Rgap 2 - Rgap 3) - 1) / 2 :=
  fact_three (by norm_num) (by norm_num)

example : exp (-Q 2) * ((Rgap 2 - Rgap 3) - (Q 2 - Q 3)) ≤ potential 2 - potential 3 :=
  step_le_potential (by norm_num) (by norm_num)

example : potential 2 ≤ ∫ t in Ioi 1, integrand t := potential_le (by norm_num)

example : ∃ y, 1 < y ∧ Rgap y = 1 := exists_Rgap_eq one_pos

example : StrictAntiOn Q (Ioi 1) := strictAntiOn_Qgap

example : Filter.Tendsto Q Filter.atTop (nhds 0) := tendsto_Qgap_atTop

end MathlibExtTest.SequentialAnonymousGap.Facts
