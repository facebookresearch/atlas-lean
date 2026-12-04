/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.Cofibration

open scoped unitInterval

universe u v

-- With empty subspace there is no restriction, so the homotopy can be constant in time.
example {X : Type u} [TopologicalSpace X] :
    Set.HasHomotopyExtensionProperty.{u, v} (∅ : Set X) := by
  intro Y _ f h h₀
  refine ⟨f.comp ContinuousMap.snd, fun _ => rfl, ?_⟩
  intro _ a
  exact (Set.notMem_empty _ a.property).elim

-- With full subspace the given homotopy already specifies the entire extension.
example {X : Type u} [TopologicalSpace X] :
    Set.HasHomotopyExtensionProperty.{u, v} (Set.univ : Set X) := by
  intro Y _ f h h₀
  let i : ContinuousMap X (Set.univ : Set X) :=
    ⟨fun x => ⟨x, Set.mem_univ x⟩, continuous_id.subtype_mk _⟩
  refine ⟨h.comp ((ContinuousMap.id I).prodMap i), ?_, ?_⟩
  · intro x
    exact h₀ (i x)
  · intro t a
    rfl
