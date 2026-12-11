/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Data.Set.Card
public import CSLibExt.Complexity.NPComplete.IsomorphicSpanningTreeDefs

/-!
# ISOMORPHIC SPANNING TREE for full binary trees: definitions

These are the definitions that the statements of
`WantedExt.Complexity.NPComplete.IsomorphicSpanningTreeFullBinaryWanted` use, moved here from that
module so that their proofs can import them from `CSLibExt`.

INSTANCE: a graph `G = (V, E)` and a full binary tree `T = (V_T, E_T)`. QUESTION: does `G`
contain a spanning tree isomorphic to `T`?

This is the restriction of ISOMORPHIC SPANNING TREE ([ND8], `IsomorphicSpanningTreeWanted`) to
full binary trees `T`. The instance type, `IsomorphicSpanningTree.WellFormed` (simple edge
lists, `T` a tree) and `IsomorphicSpanningTree.IsomorphicSpanningTreeFeasible` are the parent's,
unchanged; `WellFormed` adds that `T` is a full binary tree.

A full binary tree is a rooted tree in which every vertex has either no children or exactly two
children. `T` is given unrooted, so `IsFullBinary` asks that `T` be a tree with a vertex `r` to
serve as the root: `T` has one vertex, or `r` has degree `2` (its two children) and every other
vertex has degree `1` (a leaf: its parent only) or `3` (its parent and two children). Rooting
the tree at `r` shows that this is exactly the rooted definition. Garey and Johnson do not
define the term; the complete binary trees (all leaves at one depth) are among these trees, so a
narrower reading of the source is a special case of the problem defined here.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND8] ISOMORPHIC SPANNING TREE
(p. 207), comment "Remains NP-complete even if ... (b) T is a full binary tree [Papadimitriou
and Yannakakis, 1978]";
C. H. Papadimitriou and M. Yannakakis, "The complexity of restricted spanning tree problems",
Journal of the ACM 29(2) (1982), 285-309, doi:10.1145/322307.322309.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeFullBinary

open MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTree

/-- `T` is a full binary tree: a tree that, rooted at a suitable vertex, has one vertex, or a
root `r` of degree `2` with every other vertex of degree `1` or `3`. -/
def IsFullBinary {m : ℕ} (T : SimpleGraph (Fin m)) : Prop :=
  T.IsTree ∧ (m = 1 ∨ ∃ r : Fin m, (T.neighborSet r).ncard = 2 ∧
    ∀ v, v ≠ r → (T.neighborSet v).ncard = 1 ∨ (T.neighborSet v).ncard = 3)

/-- Well-formedness of an instance: the parent's (simple edge lists, `T` a tree), and `T` is a
full binary tree (which repeats the tree condition). -/
def WellFormed (i : IsomorphicSpanningTreeInstance) : Prop :=
  IsomorphicSpanningTree.WellFormed i ∧ IsFullBinary (TreeGraph i)

open Classical in
/-- ISOMORPHIC SPANNING TREE for full binary trees as a decision problem over bitstrings. -/
noncomputable def isomorphicSpanningTreeFullBinaryDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := IsomorphicSpanningTreeInstance) x with
  | some i => decide (WellFormed i ∧ IsomorphicSpanningTreeFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeFullBinary
