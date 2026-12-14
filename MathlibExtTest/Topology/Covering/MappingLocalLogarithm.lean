/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Covering.MappingLocalLogarithm
import Mathlib.Tactic

noncomputable section
open Set Function Topology MappingLog

-- Openness does not imply surjectivity onto every circle-valued map.
example : ContinuousMap.id UnitAddCircle ∉ (period UnitAddCircle).range := by
  rintro ⟨u, hu⟩
  let γ := AddCircle.zsmulLoop (1 : ℝ) 0 (1 : ℤ)
  let L : C(unitInterval, ℝ) := u.comp γ.toContinuousMap
  have lift : ((↑) : ℝ → UnitAddCircle) ∘ L = γ := funext fun t ↦
    (period_apply UnitAddCircle u (γ t)).symm.trans (DFunLike.congr_fun hu (γ t))
  have w := AddCircle.windingNumber_eq_div γ L lift
  have ends : L 1 = L 0 := congrArg u (γ.target.trans γ.source.symm)
  rw [ends, sub_self, zero_div] at w
  have one := AddCircle.windingNumber_zsmulLoop (p := (1 : ℝ)) 0 (1 : ℤ)
  have impossible : (1 : ℝ) = 0 := by
    simpa only [Int.cast_one] using (congrArg (fun n : ℤ ↦ (n : ℝ)) one).symm.trans w
  exact one_ne_zero impossible

end
