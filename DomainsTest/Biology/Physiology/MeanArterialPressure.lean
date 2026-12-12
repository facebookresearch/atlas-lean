/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.MeanArterialPressure

open WantedExt.Biology.MeanArterialPressureWanted

#check @meanArterialPressure

-- A constant trace `p = c` of period `1` (systolic and diastolic pressure both `c`) has mean
-- arterial pressure `c`; the example also shows the hypotheses are satisfiable.
example (c : ℝ) :
    (meanArterialPressure (fun _ => c) 1 c c one_pos continuous_const (fun _ => rfl)
      (by rw [Set.Nonempty.image_const ⟨0, by simp⟩]; exact isGreatest_singleton)
      (by rw [Set.Nonempty.image_const ⟨0, by simp⟩]; exact isLeast_singleton)).1 = c := by
  rw [(meanArterialPressure (fun _ => c) 1 c c one_pos continuous_const (fun _ => rfl)
      (by rw [Set.Nonempty.image_const ⟨0, by simp⟩]; exact isGreatest_singleton)
      (by rw [Set.Nonempty.image_const ⟨0, by simp⟩]; exact isLeast_singleton)).2]
  simp
