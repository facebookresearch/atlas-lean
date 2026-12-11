/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.PriorityQueueSpec
public import CSLibExt.Algorithms.Lean.DataStructures.PairingHeap.List2
public import CSLibExt.Algorithms.Lean.DataStructures.PairingHeap.Tree
public import CSLibExt.Algorithms.Lean.DataStructures.PairingHeap.List1
public import CSLibExt.Algorithms.Lean.DataStructures.PairingHeap.Amortized

/-!
# Pairing heaps

This module publicly imports the shared priority-queue specifications, three
pairing-heap representations, and the potential-function analyses for two of
them. In each representation `getMin` is `Option`-valued and returns a stored
root when there is one; when it returns `some x`, leastness of `x` is a
theorem under the relevant invariant, not part of the operation's definition.

The shared module
`CSLibExt.Algorithms.Lean.DataStructures.PriorityQueueSpec` defines, in
`Cslib.Algorithms.Lean`, `PriorityQueueMergeSpec` and `PriorityQueueSpec`.
Their element and carrier types are in independent universes. The first is
the 11-clause locale form, including `isEmpty`; the second has the nine
properties and a definedness clause before the merge clauses, for 10 clauses
and no `isEmpty` parameter. In both, definedness of the `Option`-valued
`getMin` under the invariant and a nonzero multiset abstraction is derived
here, not a source clause. Each representation below satisfies both
specifications for a `LinearOrder` element type.

* `PairingHeap.List2`: `Heap α := Option (Hp α)`, where `Hp.mk x hs` stores
  a root `x` and a list `hs` of child nodes of type `Hp α`. A separate
  `link` combines nonempty nodes, taking its second branch on equality;
  `merge` treats `none` as an identity, `insert` links a singleton first
  when the heap is `some`, and `delMin` returns `none` on `none` and
  `pass2 (pass1 hs)` on `some (.mk x hs)`. The invariant is `invar`, the
  abstraction is `msetHeap`, and the module also defines `mergePairs` and
  assigned `T*` costs, proves `mergePairs hs = pass2 (pass1 hs)`, and proves
  a strengthened 12-clause conjunction.
* `PairingHeap.Tree`: the carrier is Mathlib's `BinaryTree α`. For
  `.node x l r`, `l` encodes the children and `r` the remaining siblings;
  `isRoot` is `True` on `.nil` and requires `r = .nil` on a node. Its unary
  `link` acts on a tree of the form `.node x hsx (.node y hsy hs)` and leaves
  other trees unchanged. `merge` treats `.nil` as an identity and, on two
  nodes, uses their roots and left subtrees while ignoring their right
  subtrees; `insert` merges a singleton first. `delMin` returns `.nil` on
  `.nil` and `pass2 (pass1 l)` on `.node x l r`, also ignoring `r`. The
  specification invariant is `fun t => isRoot t ∧ pheap t`, and the
  abstraction is `msetTree`.
* `PairingHeap.List1`: `Heap α` is an inductive type with constructors
  `.empty` and `.hp x hs`, where `hs : List (Heap α)`, so `.empty` can occur
  in a child list. There is no separate `link`: `merge` treats `.empty` as
  an identity and directly combines two `.hp` nodes, taking its second
  branch on equality; `insert x h = merge (.hp x []) h`. `pass1` merges
  nonoverlapping adjacent pairs, `pass2 [] = .empty`,
  `pass2 (h :: hs) = merge h (pass2 hs)`, and `delMin` returns `.empty` on
  `.empty` and `pass2 (pass1 hs)` on `.hp x hs`. The invariant is `pheap`,
  the abstraction is `msetHeap`, and `mergePairs` is also defined.

`PairingHeap.Amortized` contains the `Tree` and `List2` potential-function
analyses, not a `List1` analysis. It defines their potentials and operation
bounds, `AmortizedData` values, and well-formed-history bounds of the form
`cost_sum … ≤ U_sum …`; the `Tree` `A_insert`, `A_merge`, and `A_delMin`
bounds carry `isRoot` premises, while the corresponding `List2` bounds have no heap
invariant premise. It also defines the `List2`-to-`BinaryTree` maps `trees`
and `treeHp` and proves the corresponding size and potential equalities.
The assigned costs in these statements are not measurements of Lean
execution time or claims about total runtime.

For that analysis, `PairingHeap.Amortized` publicly imports
`CSLibExt.Algorithms.Lean.DataStructures.Amortized.Framework`, which supplies
`AmortizedData`, `RoseTree` operation histories, `wf`, `cost_sum`, `U_sum`,
and `t_sum_le_U_sum`. It also publicly imports
`MathlibExt.Analysis.SpecialFunctions.Log.LogbInequalities` and uses its
`Real.ld_sum_inequality` and `Real.ld_le_2ld` logarithm inequalities.

References: M. L. Fredman, R. Sedgewick, D. D. Sleator, and R. E. Tarjan,
“The Pairing Heap: A New Form of Self-Adjusting Heap,” *Algorithmica* 1(1)
(1986), 111–129, https://doi.org/10.1007/BF01840439; the Archive of Formal
Proofs entries *Pairing Heap* (`Pairing_Heap_List1.thy`,
`Pairing_Heap_List2.thy`, and `Pairing_Heap_Tree.thy`) and *Amortized
Complexity* (`Pairing_Heap_List2_Analysis.thy`,
`Pairing_Heap_Tree_Analysis2.thy`, `Priority_Queue_ops_merge.thy`,
`Amortized_Framework.thy`, and the files named in the `MathlibExt`
logarithm module's header); the Isabelle distribution's
`HOL-Data_Structures/Priority_Queue_Specs.thy`; and T. Nipkow (ed.),
*Functional Data Structures and Algorithms*, ACM Books, 2025,
Figures 14.1–14.2, §§23.1–23.3, Exercise 23.1, and Appendix B.11. The
submodule headers give the adapted files and authors for their own contents.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean
namespace PairingHeap


end PairingHeap

end Cslib.Algorithms.Lean
