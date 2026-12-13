/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.RelativeEndpointOrbits
import MathlibExt.Topology.Homotopy.NConnectedPair
import Mathlib.Tactic

noncomputable section
open Set Metric CategoryTheory RelativeHomotopy RelativeHomotopy.Endpoint
variable {X : Type} [TopologicalSpace X] {A : Set X}
variable (s : {z : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 // ‖z.val‖ = 1}) (x : A)

-- Under positive pair connectivity main's component-injectivity theorem puts every disk
-- in the marked fiber. An ambient loop then carries any disk to any other.
example (h : Topology.IsNConnectedPair 1 A) (c d : DiskClass s x) :
    ∃ g : FundamentalGroup X x.val, g • c = d := by
  let i := TopCat.zerothHomotopyMap (TopCat.ofHom (ContinuousMap.subtypeVal A))
  have inj : Function.Injective i := (Topology.IsNConnectedPair.bijective_zerothHomotopyMap h).1
  have reach (v : DiskClass s x) : i (boundary s x v) = ZerothHomotopy.mk x.val :=
    (Set.ext_iff.mp (low_exact s x).2 _).mp ⟨v, rfl⟩
  apply MulAction.mem_orbit_iff.mp
  rw [orbit_eq]; exact inj ((reach d).trans (reach c).symm)

-- If a component of A lies in another ambient component, it has no relative disk at all.
example (b : ZerothHomotopy A) (h : TopCat.zerothHomotopyMap
    (TopCat.ofHom (ContinuousMap.subtypeVal A)) b ≠ ZerothHomotopy.mk x.val) :
    IsEmpty {c : DiskClass s x // boundary s x c = b} := by
  refine ⟨fun ⟨c, hc⟩ ↦ h ?_⟩
  exact (Set.ext_iff.mp (low_exact s x).2 b).mp ⟨c, hc⟩

end
