/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.SublinearExtinction
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis.ODE Set

-- Unit-speed linear decay attains the deadline at the endpoint, even though the
-- continuation is negative. The comparison lemma does not assume absorption after a hit.
example : ∃ T ∈ Ioc (0 : ℝ) 1, 1 - T = 0 ∧ ∀ s ∈ Ico 0 T, 0 < 1 - s := by
  have h := exists_first_zero_of_deriv_le_neg_mul_rpow (x := fun t : ℝ => 1 - t)
    (r := 0) (c := 1) (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
    (fun t _ _ => ⟨_, (hasDerivAt_id t).const_sub 1, by simp⟩)
  simpa using h

-- For square-root decay, (1-t)² hits the sharp deadline at one. Its continuation then
-- becomes positive again, so this also checks that the first hit, not a permanent zero,
-- is what the unrestricted scalar theorem guarantees.
example : ∃ T ∈ Ioc (0 : ℝ) 1, (1 - T) ^ 2 = 0 ∧ ∀ s ∈ Ico 0 T, 0 < (1 - s) ^ 2 := by
  have h := exists_first_zero_of_deriv_le_neg_mul_rpow (x := fun t : ℝ => (1 - t) ^ 2)
    (r := 1 / 2) (c := 2) (by norm_num) (by norm_num) (by norm_num) (by fun_prop) (by
      intro t _ hpos
      have ht : t < 1 := by
        by_contra! hle
        have hbad := hpos 1 ⟨zero_le_one, hle⟩
        norm_num at hbad
      refine ⟨_, ((hasDerivAt_id t).const_sub 1).pow 2, ?_⟩
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (sub_nonneg.mpr ht.le)]
      exact le_of_eq (by simp only [id_eq]; ring))
  norm_num at h ⊢
  exact h
