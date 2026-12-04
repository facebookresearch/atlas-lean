/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.RadixTrie
public meta import CSLibExt.Algorithms.Lean.DataStructures.RadixTrie

/-!
# Tests for the labeled nodes and branching prefixes of radix tries

`labeledNodes` lists each node once, behind the labels of the whole edges leading to it, so a
prefix that ends inside an edge label labels no node. Branching prefixes are checked on tries
written out node by node, whose entries the kernel can evaluate; a trie built by `buildFrom`
(through `insert`, which is defined by well-founded recursion) is checked with `#guard`
evaluation.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RadixTrieNodesTests

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.RadixTrie

-- The radix trie with the keys `[0, 0]`, `[0, 1]` and `[1]`: the root has the edges `[0]` and
-- `[1]`, and the node below `[0]` has the edges `[0]` and `[1]`.
private def t : RadixTrie ℕ ℕ :=
  .node none [([0], .node none [([0], .node (some 1) []), ([1], .node (some 2) [])]),
    ([1], .node (some 3) [])]

-- The radix trie with the keys `[0, 0, 1]` and `[0, 0, 2]`: the single edge `[0, 0]` leads to the
-- node that branches.
private def u : RadixTrie ℕ ℕ :=
  .node none [([0, 0], .node none [([1], .node (some 1) []), ([2], .node (some 2) [])])]

-- Each node of `t` once, in stored order, with its label and its number of children.
#guard ((labeledNodes [] t).map fun x => (x.1, numChildren x.2)) ==
  [([], 2), ([0], 2), ([0, 0], 0), ([0, 1], 0), ([1], 0)]

-- The labels below a given prefix start with it.
#guard ((labeledNodes [7] t).map Prod.fst) == [[7], [7, 0], [7, 0, 0], [7, 0, 1], [7, 1]]

-- No node of `u` is labeled `[0]`, which ends inside the edge `[0, 0]`.
#guard ((labeledNodes [] u).map Prod.fst) == [[], [0, 0], [0, 0, 1], [0, 0, 2]]

-- `buildFrom` inserts the last key first, so its trie for the keys of `t` lists the children in
-- the other order.
#guard ((labeledNodes [] (buildFrom [([0, 0], 1), ([0, 1], 2), ([1], 3)])).map
    fun x => (x.1, numChildren x.2)) == [([], 2), ([1], 0), ([0], 2), ([0, 1], 0), ([0, 0], 0)]

-- The branching prefixes `[]` and `[0]` of `t`, and `[0, 0]` of `u`.
example : IsBranchingPrefix t [] := ⟨0, 1, by decide, ⟨[0], 1, by decide⟩, [], 3, by decide⟩

example : IsBranchingPrefix t [0] := ⟨0, 1, by decide, ⟨[], 1, by decide⟩, [], 2, by decide⟩

example : IsBranchingPrefix u [0, 0] :=
  ⟨1, 2, by decide, ⟨[], 1, by decide⟩, [], 2, by decide⟩

-- No key of `t` continues `[1]`.
example : ¬ IsBranchingPrefix t [1] := by
  rintro ⟨a, b, -, ⟨s, v, hs⟩, -⟩
  have he : t.entries = [([0, 0], 1), ([0, 1], 2), ([1], 3)] := by decide
  rw [he] at hs
  simp at hs

-- Both keys of `u` continue `[0]` with `0`, so `[0]` is no branching prefix of `u`.
example : ¬ IsBranchingPrefix u [0] := by
  rintro ⟨a, b, hab, ⟨s, v, hs⟩, z, w, hz⟩
  have he : u.entries = [([0, 0, 1], 1), ([0, 0, 2], 2)] := by decide
  rw [he] at hs hz
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq, List.singleton_append,
    List.cons.injEq, true_and] at hs hz
  obtain ⟨⟨rfl, -⟩, -⟩ | ⟨⟨rfl, -⟩, -⟩ := hs <;> obtain ⟨⟨rfl, -⟩, -⟩ | ⟨⟨rfl, -⟩, -⟩ := hz <;>
    exact hab rfl

end Cslib.Algorithms.Lean.RadixTrieNodesTests
