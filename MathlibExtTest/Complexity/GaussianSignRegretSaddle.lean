/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianSignRegretSaddle
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory

example (s : ℝ) (ps : 0 < s) :
    let F := fun x => cdf (gaussianReal 0 1) x
    ∃ z>0, (∀ d≥0,d*F (-d/s)≤s*z*F (-z)) ∧
      s*z*F (-z)<s*z*F ((s-s*z)/s) := by
  intro F; obtain ⟨z,pz,_,opt,worse,_⟩ := gaussian_sign_regret_saddle s ps
  refine ⟨z,pz,?_,?_⟩
  · intro d hd; simpa only [neg_zero,zero_sub,max_self] using (opt d hd).1
  · have bad := worse s ps.ne'; change s*z*F (-z)<max (s*z*F ((s-s*z)/s)) (s*z*F ((-s-s*z)/s)) at bad
    have le : s*z*F ((-s-s*z)/s)≤s*z*F ((s-s*z)/s) := by
      apply mul_le_mul_of_nonneg_left _ (mul_pos ps pz).le
      exact (cdf (gaussianReal 0 1)).mono (div_le_div_of_nonneg_right (by linarith only [ps]) ps.le)
    simpa only [max_eq_left le] using bad
