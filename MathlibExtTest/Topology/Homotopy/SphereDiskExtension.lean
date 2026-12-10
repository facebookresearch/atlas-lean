/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.SphereDiskExtension

/-!
# Boundary-value tests for the disk-extension criterion
-/

open Metric ContinuousMap ContinuousMap.BasedHomotopyClass
open scoped Topology unitInterval

namespace MathlibExtTest.SphereDiskExtension

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

local notation "E" => EuclideanSpace ℝ (Fin ((n + 1) + 1))
local notation "S" => Subtype (Membership.mem (sphere (0 : E) 1))
local notation "D" => Subtype (Membership.mem (closedBall (0 : E) 1))

-- The sphere's inclusion into its ambient vector space has a based nullhomotopy at any pole.
example (s : S) :
    mk (⟨Subtype.val, continuous_subtype_val⟩ : C(S, E)) (x := s.val) (s := s) rfl =
      mk (const S s.val) rfl := by
  apply (sphere_mk_eq_const_iff_extends s s.val _ rfl).mpr
  exact ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ ↦ rfl⟩

-- A based nullhomotopy of the sphere identity would produce an actual disk retraction.
example (s : S) (h : mk (ContinuousMap.id S) (s := s) rfl = mk (const S s) rfl) :
    ∃ F : C(D, S), Function.LeftInverse F (Set.inclusion sphere_subset_closedBall) :=
  (sphere_mk_eq_const_iff_extends s s (ContinuousMap.id S) rfl).mp h

-- Restrict any disk map to its boundary. Its induced cubical class is the identity element.
example (F : C(D, X)) (s : S) (q : C(I^Fin (n + 1), S)) (hq : Function.Surjective q)
    (hb : ∀ u ∈ Cube.boundary _, q u = s)
    (hk : ∀ u v, q u = q v → u = v ∨ u ∈ Cube.boundary _ ∧ v ∈ Cube.boundary _) :
    let f := F.comp ⟨Set.inclusion sphere_subset_closedBall, continuous_inclusion _⟩
    precompCube (f s) q hb (mk f rfl) = 1 := by
  dsimp only
  apply (precompCube_sphere_eq_one_iff_extends s _ _ rfl q hq hb hk).mpr
  exact ⟨F, fun _ ↦ rfl⟩

end MathlibExtTest.SphereDiskExtension
