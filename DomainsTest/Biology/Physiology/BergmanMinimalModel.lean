/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.BergmanMinimalModel
public import Mathlib.Tactic.NormNum

open WantedExt.Biology.BergmanMinimalModelWanted

namespace DomainsTest.Biology.Physiology.BergmanMinimalModel

#check @bergmanMinimalModel

-- With `p₂ = 2` and `p₃ = 1` the insulin-sensitivity index is `1 / 2`.
example :
    (bergmanMinimalModel 1 0 1 1 2 1 (fun _ => 0) one_pos le_rfl one_pos one_pos two_pos
      one_pos continuousOn_const).insulinSensitivity = 1 / 2 := by
  rw [(bergmanMinimalModel 1 0 1 1 2 1 (fun _ => 0) one_pos le_rfl one_pos one_pos two_pos
    one_pos continuousOn_const).insulinSensitivity_eq]

-- At basal glucose with no insulin excursion, the constant trajectories `G = G_b`, `X = 0`
-- solve the model.
example :
    (bergmanMinimalModel 1 0 1 1 2 1 (fun _ => 0) one_pos le_rfl one_pos one_pos two_pos
      one_pos continuousOn_const).isSolution (fun _ => 1) (fun _ => 0) := by
  rw [(bergmanMinimalModel 1 0 1 1 2 1 (fun _ => 0) one_pos le_rfl one_pos one_pos two_pos
    one_pos continuousOn_const).solution_iff]
  refine ⟨rfl, rfl, fun t _ => ⟨?_, ?_⟩⟩ <;>
    simpa using hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) _

end DomainsTest.Biology.Physiology.BergmanMinimalModel
