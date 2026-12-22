/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.IdentifiedPolesGroup

noncomputable section
open IdentifiedPoles AlgebraicTopology Metric FundamentalGroup
namespace IdentifiedMeridianTest

-- A pole-to-pole path is not a loop on the original sphere. All longitudes give the
-- same class once the endpoints are identified, and even its fifth power is nontrivial.
example (a b : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    let p : FundamentalGroup (Quotient poles) vertex := .of (.mk (polePath a))
    let q : FundamentalGroup (Quotient poles) vertex := .of (.mk (polePath b))
    p = q ∧ p ^ 5 ≠ 1 ∧ p ∉ (map collapse (southPt 2)).range := by
  dsimp only
  have h (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      winding (.of (.mk (polePath v))) = Multiplicative.ofAdd 1 := winding_polePath v
  refine ⟨winding.injective ((h a).trans (h b).symm),fun bad ↦ ?_,?_⟩
  · have hb := congrArg winding bad; rw [map_pow,map_one,h] at hb
    exact (by decide : (5 : ℤ) ≠ 0) (congrArg Multiplicative.toAdd hb)
  · rintro ⟨g,hg⟩
    have e := (h a).symm.trans ((congrArg winding hg.symm).trans
      ((congrArg winding (projected_loop _ g)).trans winding.map_one))
    exact (by decide : (1 : ℤ) ≠ 0) (congrArg Multiplicative.toAdd e)

end IdentifiedMeridianTest
end
