/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.FourColor.Reducibility.CheckSound
public import MathlibExt.Combinatorics.FourColor.Reducibility.NetCheck

/-!
# The conversion networks are correct

The network check and the matching-program checks pass for every ring size from 6 to 14,
by kernel evaluation, so `Kempe.NetOK n` holds for these ring sizes.

## Main results

* `MetaMathlibExt.FourColor.Kempe.netOK`: `NetOK n` for `6 ≤ n ≤ 14`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

namespace Kempe

open NetCheck

-- The kernel checks below are memory-heavy (each keeps every intermediate number); elaborating
-- them one after another keeps their memory from adding up.
set_option Elab.async false

theorem progCheck_all : ∀ i < 7, progCheck (2 * (i + 1)) = true := by decide +kernel

theorem netCheck6 : netCheck 6 (netFor 6) = true := by decide +kernel
theorem netCheck7 : netCheck 7 (netFor 7) = true := by decide +kernel
theorem netCheck8 : netCheck 8 (netFor 8) = true := by decide +kernel
theorem netCheck9 : netCheck 9 (netFor 9) = true := by decide +kernel
theorem netCheck10 : netCheck 10 (netFor 10) = true := by decide +kernel
theorem netCheck11 : netCheck 11 (netFor 11) = true := by decide +kernel
theorem netCheck12 : netCheck 12 (netFor 12) = true := by decide +kernel
theorem netCheck13 : netCheck 13 (netFor 13) = true := by decide +kernel
theorem netCheck14 : netCheck 14 (netFor 14) = true := by decide +kernel

/-- **Correct networks from the network check**: if `netCheck n (netFor n)` holds, then
`NetOK n`. -/
theorem netOK_of_netCheck {n : ℕ} (h : netCheck n (netFor n) = true) : NetOK n := by
  have hn : n < 16 := by
    simp only [netCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2
  obtain ⟨h2, hwf, hg⟩ := groupOK_of_netCheck h
  exact ⟨h2, hwf, hg, fun i hi => progCheck_all i (by omega)⟩

/-- **Correct networks**: `NetOK n` for every ring size `6 ≤ n ≤ 14`. -/
theorem netOK {n : ℕ} (h6 : 6 ≤ n) (h14 : n ≤ 14) : NetOK n := by
  obtain h | h | h | h | h | h | h | h | h : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨
      n = 12 ∨ n = 13 ∨ n = 14 := by omega
  all_goals subst h
  exacts [netOK_of_netCheck netCheck6, netOK_of_netCheck netCheck7,
    netOK_of_netCheck netCheck8, netOK_of_netCheck netCheck9,
    netOK_of_netCheck netCheck10, netOK_of_netCheck netCheck11,
    netOK_of_netCheck netCheck12, netOK_of_netCheck netCheck13,
    netOK_of_netCheck netCheck14]

end Kempe

end MetaMathlibExt.FourColor
