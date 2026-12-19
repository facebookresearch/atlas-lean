/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SuccessQuotaInspectionSchedule
import Mathlib.Tactic

/-! # A universal order for success-quota inspections

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.2–2.2.3, one-sided decisions and independent repetitions, pp. 19–23. Vadhan analyzes one-sided decisions and repeated trials. The heterogeneous cost schedule and its all-quota optimality are proved here. -/

open MathlibExt.Probability.SuccessQuotaInspectionSchedule
namespace SuccessQuotaInspectionScheduleTest
-- A certain first success meets quota one; a second inspection is needed at quota two.
example : bill (fun _ : Bool ↦ 1) (fun i ↦ if i then 3 else 5) [true,false] 1=3 ∧
    bill (fun _ : Bool ↦ 1) (fun i ↦ if i then 3 else 5) [true,false] 2=8 := by norm_num [bill]
end SuccessQuotaInspectionScheduleTest
