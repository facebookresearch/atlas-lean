/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.FreelyJointedChainLangevinAsymptotics

/-!
# Weak- and strong-force limits of the freely jointed chain: tests

The examples apply
`WantedExt.Biology.Biophysics.FreelyJointedChainWanted.langevin_asymptotics` to a chain of three
segments with unit physical constants and a unit force direction.
-/

namespace DomainsTest.Biology.Biophysics.FreelyJointedChainLangevinAsymptotics

open WantedExt.Biology.Biophysics.FreelyJointedChainWanted
open Filter Topology Asymptotics

#print axioms WantedExt.Biology.Biophysics.FreelyJointedChainWanted.langevin_asymptotics

private noncomputable def direction : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

private lemma direction_unit : ‖direction‖ = 1 := by
  simp [direction]

-- The weak-force law of a three-segment chain with unit constants: `⟨r⟩(f) = f + O(f³)`.
example : (fun f => meanExtension 3 1 1 1 direction f - f) =O[𝓝 0] (fun f => f ^ 3) := by
  have h := (langevin_asymptotics 3 1 1 1 one_pos one_pos one_pos direction direction_unit).2.1
  refine h.congr_left fun f => ?_
  norm_num

-- The strong-force limit of the Langevin function.
example : (fun φ => langevin φ - (1 - 1 / φ)) =o[atTop] (fun φ => 1 / φ) :=
  (langevin_asymptotics 0 1 1 1 one_pos one_pos one_pos direction direction_unit).2.2.2

end DomainsTest.Biology.Biophysics.FreelyJointedChainLangevinAsymptotics
