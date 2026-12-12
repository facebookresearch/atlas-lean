/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.GeneralizedStructureTensor
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory intervalIntegral WantedExt.Biology.GeneralizedStructureTensorWanted

#check @dispersionParameter
#check @generalizedStructureTensor

-- The isotropic-in-angle density `ρ = 1` with mean direction `e₁` satisfies the hypotheses
-- (`∫ Θ in 0..π, sin Θ = 2`), and the value is the stated tensor.
example :
    (generalizedStructureTensor ![1, 0, 0] (fun _ => 1) (by simp [Fin.sum_univ_three])
      (fun _ _ => zero_le_one) intervalIntegrable_const (by simp [one_add_one_eq_two])).1 =
      dispersionParameter (fun _ => 1) • 1 +
        (1 - 3 * dispersionParameter (fun _ => 1)) • Matrix.vecMulVec ![1, 0, 0] ![1, 0, 0] :=
  (generalizedStructureTensor ![1, 0, 0] (fun _ => 1) (by simp [Fin.sum_univ_three])
      (fun _ _ => zero_le_one) intervalIntegrable_const (by simp [one_add_one_eq_two])).2
