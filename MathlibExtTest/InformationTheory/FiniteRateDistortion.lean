/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FiniteRateDistortion

open InformationTheory
open scoped ENNReal

-- A nonempty source and reconstruction alphabet need not give a feasible channel: the
-- zero distortion function itself cannot meet a strictly negative budget.
example (p : PMF Bool) : finiteRateDistortion p (fun _ (_ : Bool) ↦ 0) (-1) = ⊤ := by
  apply finiteRateDistortion_eq_top_of_infeasible
  intro W
  simp [distortionMean]

-- The bridge to the totalized infimum does not silently discard zero-mass atoms.
example : distortionMean (fun x y : Bool ↦ if x = y then 0 else 1)
    (PMF.pure (false, true)) = 1 := by
  classical
  unfold distortionMean
  rw [Finset.sum_eq_single (false, true)]
  · simp
  · intro xy _ hxy
    simp [PMF.pure_apply, hxy]
  · simp
