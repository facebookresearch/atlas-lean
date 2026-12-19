/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.JoinConnectivity
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic

open Set Topology
open scoped unitInterval
noncomputable section
namespace JoinConnectedTest

-- Private literal quotient used only to exercise the public theorem. The first example
-- has a circle's worth of loops in one end and a totally disconnected rational other end.
private def relation (X Y : Type) : Setoid (I × X × Y) where
  r p q := p.1 = q.1 ∧ (p.1 = 1 ∨ p.2.1 = q.2.1) ∧ (p.1 = 0 ∨ p.2.2 = q.2.2)
  iseqv := ⟨fun _ ↦ ⟨rfl, Or.inr rfl, Or.inr rfl⟩, by grind, by grind⟩
private def collapse (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    C(I × X × Y, Quotient (relation X Y)) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

example (x y : Quotient (relation UnitAddCircle ℚ)) (p q : Path x y) : p.Homotopic q := by
  have : SimplyConnectedSpace (Quotient (relation UnitAddCircle ℚ)) :=
    JoinConnectivity.simply_connected (Or.inl inferInstance) (collapse UnitAddCircle ℚ)
      isQuotientMap_quotient_mk' (fun _ _ ↦ Quotient.eq)
  exact SimplyConnectedSpace.paths_homotopic p q

-- Swapping ends is substantive: the discrete labels now survive at height zero.
example (x : Quotient (relation (Fin 3) UnitAddCircle)) :
    Subsingleton (FundamentalGroup _ x) := by
  have : SimplyConnectedSpace (Quotient (relation (Fin 3) UnitAddCircle)) :=
    JoinConnectivity.simply_connected (Or.inr inferInstance) (collapse (Fin 3) UnitAddCircle)
      isQuotientMap_quotient_mk' (fun _ _ ↦ Quotient.eq)
  infer_instance

end JoinConnectedTest
end
