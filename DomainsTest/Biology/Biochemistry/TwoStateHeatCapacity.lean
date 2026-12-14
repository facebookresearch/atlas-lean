/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biochemistry.TwoStateHeatCapacity
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Biochemistry.TwoStateHeatCapacity`

At the melting temperature `T_m = 1` with `R = 1`, `ΔH₀ = 2` and `ΔC_p = 0`, the protein is half
unfolded, so the excess heat capacity there is `2² · (1/2) · (1/2) = 1`.
-/

namespace DomainsTest.Biology.Biochemistry.TwoStateHeatCapacity

open Domains.Biology.Biochemistry.TwoStateHeatCapacity

example : deriv (fun T : ℝ =>
      Real.exp (-(2 * (1 - T / 1) + 0 * (T - 1 - T * Real.log (T / 1))) / (1 * T)) /
        (1 + Real.exp (-(2 * (1 - T / 1) + 0 * (T - 1 - T * Real.log (T / 1))) / (1 * T))) *
      (2 + 0 * (T - 1))) 1 = 1 := by
  rw [((twoState_heatCapacity (R := 1) (ΔH₀ := 2) (ΔCp := 0) (Tm := 1) one_pos one_pos).2 rfl).1
    1 one_pos]
  norm_num

#print axioms twoState_heatCapacity

end DomainsTest.Biology.Biochemistry.TwoStateHeatCapacity
