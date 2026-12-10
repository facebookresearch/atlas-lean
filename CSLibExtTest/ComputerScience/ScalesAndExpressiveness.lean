/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.ScalesAndExpressiveness
import Mathlib.Tactic.Ring

/-!
# Tests for measurement scales, invariance and graphical expressiveness

The recoding $x \mapsto 2x + 1$ is admissible for the interval scale but not for the ratio scale,
and the comparison of the values of two objects is a permissible statement for the ordinal scale.
-/

namespace CSLibExtTest.ComputerScience.ScalesAndExpressiveness

open Cslib.Visualization

/-- The recoding $x \mapsto 2x + 1$ of the reals. -/
noncomputable def affineRecoding : Equiv.Perm ℝ where
  toFun x := 2 * x + 1
  invFun y := (y - 1) / 2
  left_inv x := by
    change (2 * x + 1 - 1) / 2 = x
    ring
  right_inv y := by
    change 2 * ((y - 1) / 2) + 1 = y
    ring

/-- $x \mapsto 2x + 1$ is an admissible interval-scale recoding. -/
theorem affineRecoding_mem_interval :
    affineRecoding ∈ (scalesInvarianceExpressiveness Unit Unit Unit Unit).admissible .interval :=
  ((scalesInvarianceExpressiveness Unit Unit Unit Unit).interval_iff _).2
    ⟨2, 1, two_pos, fun _ ↦ rfl⟩

/-- $x \mapsto 2x + 1$ is not an admissible ratio-scale recoding, since it does not fix $0$. -/
theorem affineRecoding_not_mem_ratio :
    affineRecoding ∉ (scalesInvarianceExpressiveness Unit Unit Unit Unit).admissible .ratio := by
  intro hmem
  obtain ⟨a, -, h⟩ := ((scalesInvarianceExpressiveness Unit Unit Unit Unit).ratio_iff _).1 hmem
  have h0 : 2 * (0 : ℝ) + 1 = a * 0 := h 0
  rw [mul_zero, mul_zero, zero_add] at h0
  exact one_ne_zero h0

/-- For two objects $a$ and $b$, the statement $s(a) < s(b)$ is permissible for the ordinal
scale. -/
theorem lt_permissible_ordinal (a b : Bool) :
    (scalesInvarianceExpressiveness Bool Unit Unit Unit).permissible .ordinal
      (fun s ↦ s a < s b) := by
  refine ((scalesInvarianceExpressiveness Bool Unit Unit Unit).permissible_iff _ _).2 ?_
  intro s f hf
  exact (((scalesInvarianceExpressiveness Bool Unit Unit Unit).ordinal_iff f).1 hf).lt_iff_lt

end CSLibExtTest.ComputerScience.ScalesAndExpressiveness
