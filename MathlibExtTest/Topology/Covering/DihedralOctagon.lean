/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Covering.DihedralOctagon
import Mathlib.Tactic

noncomputable section
open OctagonCover Set DihedralGroup
namespace OctagonCoverTest

-- The eight vertices include the seam from vertex 7 back to vertex 0.
example : oct 7 = sr 1 ∧ oct 0 = r 0 := by decide
example : (edge (oct 7) true) 1 = vertex (oct 0) := (edge (oct 7) true).target.trans
  (congrArg vertex (by decide : oct 7 * mirror true = oct 0))

-- These are parallel geometric intervals, not the same interval traversed backwards.
example (i : Fin 8) : side i false ⟨1 / 2, by norm_num, by norm_num⟩ ≠
    side i true ⟨1 / 2, by norm_num, by norm_num⟩ := by
  apply side_interiors_disjoint
  · intro e; have h := congrArg Subtype.val e; norm_num at h
  · intro e; have h := congrArg Subtype.val e; norm_num at h

example (t : unitInterval) : project (side 7 true t) = petal true (unitInterval.symm t) :=
  side_projection 7 true t

example (t : unitInterval) :
    polygonHomeomorph (Quotient.mk _ (((4 : Fin 8), false), t)) = side 4 false t :=
  polygon_at ..

-- In traversal order, a then b advances one rotation, while b then a retreats one.
example (g : DihedralGroup 4) :
    covering.monodromy (.mk ((petal false).trans (petal true))) (labels origin g) =
      labels origin (g * r 1) ∧
    covering.monodromy (.mk ((petal true).trans (petal false))) (labels origin g) =
      labels origin (g * r (-1)) := petal_pair g

example : covering.monodromy ((generator true * generator false) ^ (2 : ℤ)).asHom
    (labels origin 1) ≠ labels origin 1 := by
  intro e; have h := (alternating_closed 2 1).mp e; omega

example (g : DihedralGroup 4) :
    covering.monodromy ((generator true * generator false) ^ (-8 : ℤ)).asHom
      (labels origin g) = labels origin g := (alternating_closed _ _).mpr (by decide)

-- One edge is not a closed lift, but two positive traversals of that petal close everywhere.
example (g : DihedralGroup 4) : covering.monodromy (.mk (petal false)) (labels origin g) ≠
    labels origin g := by
  rw [transport]; intro h
  have e := mul_left_cancel (((labels origin).injective h).trans (mul_one g).symm)
  exact (by decide : mirror false ≠ 1) e
example (g : DihedralGroup 4) : covering.monodromy (.mk ((petal true).trans (petal true)))
    (labels origin g) = labels origin g := by
  rw [Path.Homotopic.Quotient.mk_trans, IsCoveringMap.monodromy_trans_apply,
    transport, transport, step_twice]

-- The subgroup statement is at an actual marked point; it also holds at a reflected sheet.
example : (FundamentalGroup.mapOfEq ⟨project, covering.continuous⟩
    (project_vertex (sr 3))).range = Subgroup.normalClosure
      ({generator false ^ 2, generator true ^ 2, (generator false * generator true) ^ 4} :
        Set (FundamentalGroup _ origin)) := marked_subgroup _

-- Distinguish left deck action from right monodromy at an interior point on a reflection edge.
example (t : unitInterval) : deckEquiv (sr 0) • edge (r 1) true t = edge (sr 1) true t := by
  rw [deckEquiv_apply, translate_edge]
  exact congrArg (fun g : DihedralGroup 4 ↦ edge g true t) (by decide)

example : IsQuotientCoveringMap project (deck project) := regular

end OctagonCoverTest
