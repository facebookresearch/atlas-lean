/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.SublinearExtinction
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis.ODE Set

-- Unit-speed linear decay attains the deadline at the endpoint, even though the
-- continuation is negative. The comparison lemma does not assume absorption after a hit.
example : ∃ T ∈ Ioc (0 : ℝ) 1, 1 - T = 0 ∧ ∀ s ∈ Ico 0 T, 0 < 1 - s := by
  have h := exists_first_zero_of_deriv_le_neg_mul_rpow (x := fun t : ℝ => 1 - t)
    (r := 0) (c := 1) (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
    (fun t _ _ => ⟨_, (hasDerivAt_id t).const_sub 1, by simp⟩)
  simpa using h
