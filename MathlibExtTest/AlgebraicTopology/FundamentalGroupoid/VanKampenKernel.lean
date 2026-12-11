/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.FundamentalGroupoid.VanKampenKernel
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open FundamentalGroup Set Monoid.Coprod
open MathlibExt.Topology.Homotopy.VanKampenWanted

variable {X : Type*} [TopologicalSpace X] (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
  (hc : U ∪ V = univ) (pcU : IsPathConnected U) (pcV : IsPathConnected V) (b : (U ∩ V : Set X))

-- If the overlap is simply connected, no relations beyond those within the factors are needed.
example [SimplyConnectedSpace (U ∩ V : Set X)] :
    Function.Injective (Monoid.Coprod.lift (map (inclusionSub U) (inclusionInterLeft U V b))
      (map (inclusionSub V) (inclusionInterRight U V b))) := by
  have hpc : IsPathConnected (U ∩ V) := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  rw [← MonoidHom.ker_eq_bot_iff, ker_vanKampen_two U V hU hV hc pcU pcV hpc b]
  apply le_antisymm _ bot_le
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨w, rfl⟩
  have hw : w = 1 := Subsingleton.elim ..
  simp [hw]
