/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LatticeOfGroupTopologiesModularKourovka14Problem4NilpotentGroupTopologyLatticeNotModularHolds

/-!
# A strict modular-law failure in a nilpotent group's topology lattice

The existence theorem gives a nilpotent group and three group topologies that violate the modular
law, with a strict comparison between the first and third topologies.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 14.4 (V. I. Arnautov).
-/

namespace MathlibExtTest.GroupTheory
namespace
  LatticeOfGroupTopologiesModularKourovka14Problem4NilpotentGroupTopologyLatticeNotModularHolds

open MathlibExt.GroupTheory.LatticeOfGroupTopologiesModularKourovka14Problem4Wanted

example : ∃ (G : Type) (_ : Group G), Group.IsNilpotent G ∧
    ∃ a b c : GroupTopology G, a < c ∧ ¬ (a ⊔ b) ⊓ c ≤ a ⊔ (b ⊓ c) := by
  classical
  obtain ⟨G, hG, hn, hm⟩ := nilpotentGroupTopologyLatticeNotModular_holds
  refine ⟨G, hG, hn, ?_⟩
  by_contra h
  apply hm
  refine ⟨fun {a} b {c} hac => ?_⟩
  by_cases heq : a = c
  · subst c
    exact inf_le_right.trans le_sup_left
  · by_contra hfail
    exact h ⟨a, b, c, lt_of_le_of_ne hac heq, hfail⟩

end LatticeOfGroupTopologiesModularKourovka14Problem4NilpotentGroupTopologyLatticeNotModularHolds
end MathlibExtTest.GroupTheory
