/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Logic.Relation

/-!
# Heaps as graphs and reachability

An abstract heap has a finite set of allocated addresses, directed pointer edges between
allocated cells, and a set of allocated cells designated as roots. An allocated cell is reachable
if a finite walk from some root leads to it, including a walk of length zero. A heap with no roots
has no reachable cells, even if it has pointer cycles. The model does not describe allocation,
mutation, or a garbage-collection algorithm.

## References

* Richard Jones, Antony Hosking, and Eliot Moss, *The Garbage Collection Handbook: The Art of
  Automatic Memory Management*, Chapman & Hall/CRC, 2011, §1.2 and Figure 1.3.
-/

public section

namespace Cslib.IMP

/-- **Heap as a graph.** A heap over an address type `Addr` consists of a finite set of allocated
addresses, a directed graph whose vertices are exactly those addresses, and a set of root cells.
An edge from `u` to `v` means that cell `u` stores a pointer to cell `v`. A cell may have any number
of successors, including none, and may point to itself. Only allocated cells can be roots or
endpoints of edges. Both the allocated set and the root set may be empty. Roots model heap cells
referenced directly from outside the heap; see Jones, Hosking, and Moss, §1.2, Figure 1.3. -/
structure HeapGraph (Addr : Type*) where
  /-- The addresses allocated in the heap. -/
  cells : Finset Addr
  /-- Directed edges from each allocated cell to the cells it points to. -/
  graph : Digraph {a // a ∈ cells}
  /-- The allocated cells designated as roots. -/
  roots : Set {a // a ∈ cells}

namespace HeapGraph

variable {Addr : Type*}

/- Constructor equation for the allocated addresses. -/
theorem mk_cells (cells : Finset Addr) (graph : Digraph {a // a ∈ cells})
    (roots : Set {a // a ∈ cells}) : (HeapGraph.mk cells graph roots).cells = cells := rfl

/- Constructor equation for pointer edges, transporting the allocation proofs to `cells`. -/
theorem mk_adj_iff (cells : Finset Addr) (graph : Digraph {a // a ∈ cells})
    (roots : Set {a // a ∈ cells}) (u v : {a // a ∈ (HeapGraph.mk cells graph roots).cells}) :
    (HeapGraph.mk cells graph roots).graph.Adj u v ↔
      graph.Adj
        ⟨u.val, Eq.mp (congrArg (u.val ∈ ·) (mk_cells cells graph roots)) u.property⟩
        ⟨v.val, Eq.mp (congrArg (v.val ∈ ·) (mk_cells cells graph roots)) v.property⟩ := Iff.rfl

/- Constructor equation for membership in the root set. -/
theorem mem_roots_mk_iff (cells : Finset Addr) (graph : Digraph {a // a ∈ cells})
    (roots : Set {a // a ∈ cells}) (v : {a // a ∈ (HeapGraph.mk cells graph roots).cells}) :
    v ∈ (HeapGraph.mk cells graph roots).roots ↔
      (⟨v.val, Eq.mp (congrArg (v.val ∈ ·) (mk_cells cells graph roots)) v.property⟩ :
        {a // a ∈ cells}) ∈ roots := Iff.rfl

/-- **Reachability from heap roots.** An allocated cell `v` of `H` is reachable if there is a root
`r ∈ H.roots` such that `(r, v)` belongs to the reflexive-transitive closure of the successor
relation. Each root is reachable by a walk of length zero; no cell is reachable if the root set is
empty. See Jones, Hosking, and Moss, *The Garbage Collection Handbook*, §1.2. -/
def Reachable (H : HeapGraph Addr) (v : {a // a ∈ H.cells}) : Prop :=
  ∃ r ∈ H.roots, Relation.ReflTransGen H.graph.Adj r v

/-- **Root and walk characterization of reachable cells.** An allocated cell `v` is reachable in
`H` if and only if some root `r` is related to `v` by the reflexive-transitive closure of the
pointer edges of `H`, so a root itself needs no outgoing edge to be reachable. -/
theorem reachable_iff {H : HeapGraph Addr} {v : {a // a ∈ H.cells}} :
    H.Reachable v ↔ ∃ r ∈ H.roots, Relation.ReflTransGen H.graph.Adj r v :=
  Iff.rfl

end HeapGraph

end Cslib.IMP
