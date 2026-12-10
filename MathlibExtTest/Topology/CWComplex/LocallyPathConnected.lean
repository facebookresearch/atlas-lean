/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CWComplex.LocallyPathConnected
import Mathlib.Topology.CWComplex.Classical.Subcomplex
import Mathlib.Topology.Instances.RatLemmas

/-!
# Tests of local path-connectedness for CW complexes
-/

open Set Topology

namespace MathlibExtTest.CWLocallyPathConnected

-- The topology tested here is that of the subcomplex, even when the subset is not open in the
-- ambient complex: the path components of every relatively open subset are open in it.
example {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
    (K : CWComplex.Subcomplex C) (U : Set (K : Set X)) (hu : IsOpen U) (x : (K : Set X)) :
    IsOpen (pathComponentIn U x) := hu.pathComponentIn x

-- In an infinite discrete CW space the characteristic sum really hits every point via a disk;
-- it cannot use a point of the empty base instead.
example (x : ℕ) : ∃ i z, RelCWComplex.characteristicSum (univ : Set ℕ) (.inr ⟨i, z⟩) =
    ⟨x, mem_univ x⟩ := by
  obtain ⟨a, ha⟩ := (RelCWComplex.isQuotientMap_characteristicSum (univ : Set ℕ)).surjective
    ⟨x, mem_univ x⟩
  rcases a with a | ⟨i, z⟩
  · exact a.property.elim
  · exact ⟨i, z, ha⟩

-- The base condition is essential: the rationals relative to themselves have no attached cells.
@[instance_reducible] private def ratAsBase : RelCWComplex (univ : Set ℚ) univ where
  cell _ := Empty
  map _ i := nomatch i
  source_eq _ i := nomatch i
  continuousOn _ i := nomatch i
  continuousOn_symm _ i := nomatch i
  pairwiseDisjoint' := fun i ↦ i.2.elim
  disjointBase' _ i := nomatch i
  mapsTo _ i := nomatch i
  closed' _ _ h := by simpa using h.2
  isClosedBase := isClosed_univ
  union' := by simp

example : Nonempty (RelCWComplex (univ : Set ℚ) univ) ∧
    ¬ LocallyPathConnectedSpace (univ : Set ℚ) := by
  refine ⟨⟨ratAsBase⟩, fun h ↦ ?_⟩
  let _ : LocallyPathConnectedSpace ℚ := (Homeomorph.Set.univ ℚ).locallyPathConnectedSpace
  have ho := (isClopen_connectedComponent (x := (0 : ℚ))).isOpen
  rw [connectedComponent_eq_singleton] at ho
  exact not_isOpen_singleton (0 : ℚ) ho

end MathlibExtTest.CWLocallyPathConnected
