/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.CascadeDominantTimeConstant
import Mathlib.Tactic.NormNum

/-!
# Tests for the dominant time constant of a linear cascade

For two stages with rates `2` and `1` (time constants `1/2` and `1`) and gain `1`, the impulse
response is `e^{-t} - e^{-2t}`, and its ratio to `e^{-t}` tends to `1`.
-/

namespace DomainsTest.Biology.Dynamics.CascadeDominantTimeConstant

open MathlibExt.Biology.Dynamics.LinearCascade Filter Finset
open scoped Topology

example : StrictAnti (![2, 1] : Fin 2 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

example : Tendsto (fun t : ℝ =>
    (1 * ∑ i, Real.exp (-(![2, 1] : Fin 2 → ℝ) i * t) /
        ∏ j ∈ univ.erase i, ((![2, 1] : Fin 2 → ℝ) j - (![2, 1] : Fin 2 → ℝ) i)) /
      (1 / (∏ j ∈ univ.erase (Fin.last 1),
          ((![2, 1] : Fin 2 → ℝ) j - (![2, 1] : Fin 2 → ℝ) (Fin.last 1))) *
        Real.exp (-(![2, 1] : Fin 2 → ℝ) (Fin.last 1) * t))) atTop (𝓝 1) := by
  refine tendsto_cascadeResponse_div (n := 1) ![2, 1] ?_ 1 one_ne_zero
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

end DomainsTest.Biology.Dynamics.CascadeDominantTimeConstant
