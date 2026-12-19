/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.JoinCover
import MathlibExt.Topology.Category.TopCat.ZerothHomotopy

open Set Function
namespace JoinCoverTest

-- A bijection of actual π₀ sets suffices; it need not have a continuous section on points.
example {J : Type} [TopologicalSpace J] (U V : Set J) (hu : IsOpen U) (hv : IsOpen V)
    (cov : U ∪ V = univ) (a b : J)
    (H : (ContinuousMap.subtypeVal U).Homotopy (ContinuousMap.const U a))
    (K : (ContinuousMap.subtypeVal V).Homotopy (ContinuousMap.const V b))
    (components : Bijective (TopCat.zerothHomotopyMap
      (TopCat.ofHom (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V)))))
    (x : J) (p : Path x x) : p.Homotopic (Path.refl x) := by
  have : SimplyConnectedSpace J := by
    apply JoinConnectivity.open_cover U V hu hv cov a b H K
    · intro v; obtain ⟨c,hc⟩ := components.surjective (ZerothHomotopy.mk v)
      obtain ⟨w,rfl⟩ := ZerothHomotopy.mk_surjective c
      exact ⟨w,Quotient.exact hc⟩
    · intro w z h
      exact Quotient.exact (components.injective (a₁ := ZerothHomotopy.mk w)
        (a₂ := ZerothHomotopy.mk z) (ZerothHomotopy.sound h.somePath))
  exact SimplyConnectedSpace.paths_homotopic p _

end JoinCoverTest
