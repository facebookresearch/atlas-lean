/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ClassEquationCentralizerIndices

/-!
# Tests for the class equation in terms of centralizer indices

In a finite commutative group every conjugacy class is a single element, so all of the group is a
set of representatives.
-/

namespace MathlibExtTest.GroupTheory.ClassEquationCentralizerIndices

open MetaMathlibExt

private theorem univ_representatives (G : Type*) [CommGroup G] [Fintype G] (g : G) :
    ∃! r, r ∈ (Finset.univ : Finset G) ∧ r ∈ BurnsidePaqb.conjClass g :=
  ⟨g, ⟨Finset.mem_univ _, BurnsidePaqb.mem_conjClass_iff.mpr (IsConj.refl g)⟩,
    fun _ hr => isConj_iff_eq.mp (BurnsidePaqb.mem_conjClass_iff.mp hr.2)⟩

example (G : Type*) [CommGroup G] [Fintype G] :
    Fintype.card G = ∑ r ∈ (Finset.univ : Finset G), (Subgroup.centralizer {r}).index :=
  (card_eq_sum_index_centralizer Finset.univ (univ_representatives G)).1

end MathlibExtTest.GroupTheory.ClassEquationCentralizerIndices
