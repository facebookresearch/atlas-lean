/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CWComplex.FiniteCompact
import Mathlib.Topology.CWComplex.Classical.Subcomplex

/-!
# Tests of compactness for finite CW complexes
-/

open Set Topology

namespace MathlibExtTest.FiniteCWCompact

variable {X : Type*} [TopologicalSpace X] {C D : Set X}

-- Compactness of the underlying space itself when the cells cover the whole space.
example [CWComplex (univ : Set X)] [CWComplex.Finite (univ : Set X)] : CompactSpace X :=
  isCompact_univ_iff.mp CWComplex.isCompact_of_finite

-- A finite subcomplex of a possibly infinite CW complex is compact.
example [T2Space X] [CWComplex C] (K : CWComplex.Subcomplex C) [CWComplex.Finite (K : Set X)] :
    CompactSpace (K : Set X) := inferInstance

-- Noncompactness of the base cannot be fixed by adjoining just finitely many cells.
example [RelCWComplex C D] [RelCWComplex.Finite C] (h : ¬ IsCompact D) : ¬ IsCompact C :=
  fun hc ↦ h ((RelCWComplex.isCompact_iff_base_of_finite (C := C)).mp hc)

-- The real line relative to itself has zero added cells but is not compact.
local instance lineAsBase : RelCWComplex (univ : Set ℝ) univ where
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

example : RelCWComplex.Finite (univ : Set ℝ) ∧ ¬ IsCompact (univ : Set ℝ) := by
  refine ⟨RelCWComplex.finite_of_finite_cells ?_, ?_⟩
  · change Finite (Σ _ : ℕ, Empty)
    infer_instance
  · exact fun h ↦ not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)
      (isCompact_univ_iff.mp h)

end MathlibExtTest.FiniteCWCompact
