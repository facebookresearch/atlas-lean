/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.OscillatoryInverseThreshold
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Set Real

-- Lebl's original parameter: a positive derivative at zero, but no injectivity on any
-- open interval containing zero, even if the interval is not centered there.
example : Differentiable ℝ (oscillatoryPerturbation 2) ∧ deriv (oscillatoryPerturbation 2) 0 = 1 ∧
    ∀ a b : ℝ, a < 0 → 0 < b → ¬ InjOn (oscillatoryPerturbation 2) (Ioo a b) := by
  refine ⟨fun x => (hasDerivAt_oscillatoryPerturbation 2 x).differentiableAt,
    by simpa using (hasDerivAt_oscillatoryPerturbation 2 0).deriv, ?_⟩
  intro a b ha hb hinj
  have h := (exists_injOn_oscillatoryPerturbation_iff 2).mp
    ⟨min (-a) b, lt_min (by linarith) hb, hinj.mono
      (Ioo_subset_Ioo (by linarith [min_le_left (-a) b]) (min_le_right (-a) b))⟩
  norm_num at h

-- The boundary is excluded at both signs; the non-strict criterion would be false.
example (r : ℝ) (hr : 0 < r) :
    ¬ InjOn (oscillatoryPerturbation 1) (Ioo (-r) r) ∧
    ¬ InjOn (oscillatoryPerturbation (-1)) (Ioo (-r) r) := by
  constructor <;> intro h
  · have := (exists_injOn_oscillatoryPerturbation_iff 1).mp ⟨r, hr, h⟩
    norm_num at this
  · have := (exists_injOn_oscillatoryPerturbation_iff (-1)).mp ⟨r, hr, h⟩
    norm_num at this

example : ∃ r > 0, InjOn (oscillatoryPerturbation (-(3 / 4))) (Ioo (-r) r) :=
  (exists_injOn_oscillatoryPerturbation_iff _).mpr (by norm_num)
