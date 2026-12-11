/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.TanglegramDoubleCosets

/-! # Tests for tanglegram classification -/

@[expose] public section

namespace Phylogenetics.Tanglegram.Tests

private abbrev edge := SimpleGraph.completeGraph (Fin 2)

private theorem edge_degree : ∀ i : Fin 2, edge.degree i = 1 := by decide

private def twoLeafTree : MarkedTree 2 false :=
  ⟨{ V := Fin 2
     G := edge
     isTree := by
       rw [SimpleGraph.isTree_iff_connected_and_card]
       refine ⟨SimpleGraph.connected_top, ?_⟩
       rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
       decide
     label := (Equiv.sumEmpty (Fin 2) (Fin 0)).trans
       { toFun := fun i => ⟨i, edge_degree i⟩
         invFun := Subtype.val
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl }
     degree_eq_three := fun v hv => False.elim (hv (edge_degree v)) },
   fun j => Fin.elim0 j⟩

-- Both permutations of the two leaves extend to actual graph automorphisms.
private theorem edge_aut (p : Equiv.Perm (Fin 2)) : p ∈ leafAut twoLeafTree :=
  ⟨SimpleGraph.Iso.completeGraph p, fun _ => rfl, fun j => Fin.elim0 j⟩

example : Isomorphic twoLeafTree twoLeafTree 1 (Equiv.swap 0 1) :=
  ⟨1, (leafAut twoLeafTree).one_mem, _, edge_aut (Equiv.swap 0 1), by simp⟩

-- The bijection takes a quotient representative to the double coset of the same matching.
example {n : ℕ} {r : Bool} (T S : MarkedTree n r) (w : Equiv.Perm (Fin n)) :
    orderedClassesEquivDoubleCosets T S (Quot.mk _ w) = DoubleCoset.mk (leafAut S) (leafAut T) w :=
  rfl

-- Identical trees admit reversal even when the matching is not an involution.
example {n : ℕ} (T : MarkedTree n true) (w : Equiv.Perm (Fin n)) :
    UnorderedIsomorphic T T w w⁻¹ :=
  Or.inr ⟨1, (leafAut T).one_mem, 1, (leafAut T).one_mem, by simp⟩

-- Different tree shapes do not lose another distinction when the order is forgotten.
example {n : ℕ} {r : Bool} (T S : MarkedTree n r) (hne : ∀ p, ¬Induces T S p)
    (w v : Equiv.Perm (Fin n)) : UnorderedIsomorphic T S w v ↔ Isomorphic T S w v := by
  rw [unorderedIsomorphic_iff, isomorphic_iff_mem_doubleCoset]
  exact or_iff_left fun ⟨p, hp, _⟩ => hne p hp

end Phylogenetics.Tanglegram.Tests
