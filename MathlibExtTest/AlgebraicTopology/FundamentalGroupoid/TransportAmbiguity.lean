/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.FundamentalGroupoid.TransportAmbiguity
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Tactic

/-! Endpoint independence does not make all paths with those endpoints homotopic. -/

noncomputable section

open FundamentalGroup FundamentalGroup.Transport
namespace TransportAmbiguityTest

private abbrev b : UnitAddCircle := ((0 : ℝ) : UnitAddCircle)
private abbrev wind (k : ℤ) : Path b b := AddCircle.zsmulLoop (1 : ℝ) 0 k

-- Even loops of different winding give *equal isomorphisms*, but never the same path class.
example (j k : ℤ) (hjk : j ≠ k) :
    fundamentalGroupMulEquivOfPath (wind j) = fundamentalGroupMulEquivOfPath (wind k) ∧
      ¬ (wind j).Homotopic (wind k) := by
  have hc : IsMulCommutative (FundamentalGroup UnitAddCircle b) :=
    (AddCircle.windingNumberIso b).symm.surjective.isMulCommutative
  refine ⟨(at_pair_iff (Path.refl b)).mpr hc _ _, fun h ↦ hjk ?_⟩
  have eq := congrArg (fun p : Path.Homotopic.Quotient b b ↦ AddCircle.windingNumber (fromPath p))
    (Path.Homotopic.Quotient.eq.mpr h)
  exact (AddCircle.windingNumber_zsmulLoop 0 j).symm.trans
    (eq.trans (AddCircle.windingNumber_zsmulLoop 0 k))

-- A nonconstant circle path has a well-defined transport even with distinct endpoints;
-- the arbitrary reference can include a full extra winding at its start.
example {y : UnitAddCircle} (r : Path b y) {G : Type*} [Group G]
    (φ : G →* FundamentalGroup UnitAddCircle b) (k : ℤ) :
    (markedCoordinates φ r (difference ((wind k).trans r) r)).val = post φ r := by
  rw [markedCoordinates_path]
  have hc : IsMulCommutative (FundamentalGroup UnitAddCircle b) :=
    (AddCircle.windingNumberIso b).symm.surjective.isMulCommutative
  exact congrArg (fun e : FundamentalGroup UnitAddCircle b ≃* FundamentalGroup UnitAddCircle y ↦
    e.toMonoidHom.comp φ) ((at_pair_iff r).mpr hc _ _)

-- Between points in different discrete components the range of actual transports is empty,
-- even though the endpoint fundamental groups are isomorphic.
example : IsEmpty (Set.range (fun p : Path false true ↦ fundamentalGroupMulEquivOfPath p)) := by
  constructor; rintro ⟨_, p, rfl⟩
  have eq : (false : Bool) = true :=
    p.source.symm.trans ((p.continuous.isConst_of_preconnectedSpace 0 1).trans p.target)
  exact Bool.noConfusion eq

end TransportAmbiguityTest
