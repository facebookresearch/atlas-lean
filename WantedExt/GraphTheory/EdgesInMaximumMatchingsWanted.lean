/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Matching.MaximumMatching

/-!
# Edges in some but not every maximum matching
-/

namespace MathlibExt.Combinatorics.Matching

/-- **Berge's characterization of edges in some but not every maximum matching.**
Let `M` be a maximum matching of a finite simple graph `G`. An edge `e` of `G`
belongs to some but not every maximum matching if and only if it lies on a
positive even-length simple path starting at an `M`-free vertex, or on an
even-length simple cycle, with edges alternating in and out of `M` in either case.
No freeness assumption is imposed on the final vertex of the path: the first edge is
outside `M`, and the positive even length makes the last edge an edge of `M`. For a cycle,
appending the first edge checks alternation across the last and first edges as well.

Source: J.-C. Régin,
[A filtering algorithm for constraints of difference in CSPs](https://cdn.aaai.org/AAAI/1994/AAAI94-055.pdf),
AAAI-94, p. 364, Definition 6 and Property 1 (attributed to Berge).
-/
public theorem_wanted mem_some_but_not_all_maximum_matchings_iff {V : Type*} [Finite V]
    (G : SimpleGraph V) (M : G.Subgraph) (hM : IsMaximumMatching G M)
    (e : Sym2 V) (he : e ∈ G.edgeSet) :
    ((∃ N : G.Subgraph, IsMaximumMatching G N ∧ e ∈ N.edgeSet) ∧
      (∃ N : G.Subgraph, IsMaximumMatching G N ∧ e ∉ N.edgeSet)) ↔
    (∃ (u v : V) (p : G.Walk u v),
      p.IsPath ∧ 0 < p.length ∧ Even p.length ∧ u ∉ M.verts ∧ e ∈ p.edges ∧
        p.edges.IsChain (fun a b => (a ∈ M.edgeSet) ≠ (b ∈ M.edgeSet))) ∨
    (∃ (u : V) (c : G.Walk u u),
      c.IsCycle ∧ Even c.length ∧ e ∈ c.edges ∧
        (c.edges ++ c.edges.take 1).IsChain (fun a b => (a ∈ M.edgeSet) ≠ (b ∈ M.edgeSet)))

end MathlibExt.Combinatorics.Matching
