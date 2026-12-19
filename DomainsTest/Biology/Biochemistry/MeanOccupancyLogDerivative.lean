/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.MeanOccupancyLogDerivative
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for the mean occupancy as a logarithmic derivative

For one site with `β₁ = 1`, `P(x) = 1 + x` and the mean occupancy at `x = 1` is `1/2`, which is
`x P'(x) / P(x) = 1 · 1 / 2`.
-/

namespace DomainsTest.Biology.Biochemistry.MeanOccupancyLogDerivative

open MathlibExt.Biology.Biochemistry.BindingPolynomial

example : (∑ i : Fin 2, (i.val : ℝ) * ((fun _ => (1 : ℝ)) i * (1 : ℝ) ^ i.val /
    ∑ j : Fin 2, (fun _ => (1 : ℝ)) j * (1 : ℝ) ^ j.val)) = 1 / 2 := by
  simp [Fin.sum_univ_two]

example : (0 : ℝ) < ∑ i : Fin 2, (fun _ => (1 : ℝ)) i * (3 : ℝ) ^ i.val :=
  (meanOccupancy_eq_logDeriv 1 (fun _ => 1) (fun _ => zero_le_one) rfl).2.1 3 (by norm_num)

end DomainsTest.Biology.Biochemistry.MeanOccupancyLogDerivative
