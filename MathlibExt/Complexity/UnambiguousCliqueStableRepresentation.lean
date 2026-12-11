/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Classical in
/-- **Unambiguous rectangle covers as clique–independent-set representations.**
For any Boolean two-party input table and natural number $r$, the true entries are the
union of $r$ rectangles with at most one witness rectangle per input if and only if the
following representation exists. On a common simple graph with $r$ vertices, each row is
assigned a clique and each column an independent set; the table entry is true exactly when
the two assigned sets intersect. Empty rectangles, cliques, and independent sets are allowed.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 1, clique and independent set example, pp. 15–16, and
Exercises 1.2 and 1.6, pp. 29–30.
The representation uses the unique-intersection promise; it does not assert a protocol cost. -/
theorem unambiguous_clique_stable_representation {X Y : Type*} (f : X → Y → Bool) (r : ℕ) :
    (∃ (A : Fin r → Set X) (B : Fin r → Set Y),
      (∀ x y, f x y = true ↔ ∃ i, x ∈ A i ∧ y ∈ B i) ∧
      ∀ x y i j, x ∈ A i → y ∈ B i → x ∈ A j → y ∈ B j → i=j) ↔
    ∃ (G : SimpleGraph (Fin r)) (L : X → Finset (Fin r)) (R : Y → Finset (Fin r)),
      (∀ x, G.IsClique (L x : Set (Fin r))) ∧ (∀ y, Gᶜ.IsClique (R y : Set (Fin r))) ∧
      ∀ x y, f x y = true ↔ ∃ i ∈ L x, i ∈ R y := by
  classical
  constructor
  · rintro ⟨A,B,cover,unique⟩
    let G : SimpleGraph (Fin r) := { Adj := fun i j => i ≠ j ∧ ∃ x, x ∈ A i ∧ x ∈ A j
                                     symm := ⟨fun _ _ ⟨ne,x,a,b⟩ => ⟨ne.symm,x,b,a⟩⟩
                                     loopless := ⟨fun _ h => h.1 rfl⟩ }
    refine ⟨G,fun x => univ.filter fun i => x ∈ A i,fun y => univ.filter fun i => y ∈ B i,?_,?_,?_⟩
    · intro x i a j b ne; exact ⟨ne,x,(mem_filter.mp a).2,(mem_filter.mp b).2⟩
    · intro y i a j b ne
      apply (G.compl_adj i j).mpr; refine ⟨ne,?_⟩; rintro ⟨_,x,ai,aj⟩
      exact ne (unique x y i j ai (mem_filter.mp a).2 aj (mem_filter.mp b).2)
    · simpa using cover
  · rintro ⟨G,L,R,cl,ind,entry⟩
    refine ⟨fun i => {x | i ∈ L x},fun i => {y | i ∈ R y},entry,?_⟩
    intro x y i j ai bi aj bj; by_contra ne
    exact ((G.compl_adj i j).mp (ind y bi bj ne)).2 (cl x ai aj ne)

end MathlibExt.Computability.CommunicationComplexity
