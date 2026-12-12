/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import MathlibExt.Combinatorics.Digraph.SpanningArborescenceCount
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Exact network counts by restoration from spanning trees -/

@[expose] public section

namespace PhylogeneticNetwork

/-- A finite simple digraph with decidable adjacency is tree-child when every vertex with
a child has a child of indegree one. On binary networks this includes both tree and leaf
children and applies to the root as well as to the other nonleaves.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), p. 258,
https://ajc.maths.uq.edu.au/v81.p257. -/
def TreeChild {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v, (∃ w, G.Adj v w) → ∃ w, G.Adj v w ∧ (degrees G w).1 = 1

/-- A digraph has no shortcut if no edge `u → v` can be replaced by an edge `u → w`
followed by a nonempty walk from `w` to `v`. In a DAG the latter is a path of total
length at least two. A normal binary network is tree-child and has no shortcut.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), p. 258,
https://ajc.maths.uq.edu.au/v81.p257. -/
def ShortcutFree {V : Type*} (G : Digraph V) : Prop :=
  ∀ u v, G.Adj u v → ¬ ∃ w, G.Adj u w ∧ Relation.TransGen G.Adj w v

/-- For a finite simple digraph with decidable adjacency and a designated root `r`, the
number of nonroot vertices with indegree two. In a binary network these are exactly the
reticulations, since the root has indegree zero.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), p. 258,
https://ajc.maths.uq.edu.au/v81.p257. -/
def reticulations {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (r : V) : ℕ :=
  (Finset.univ.filter (fun v : {v : V // v ≠ r} => (degrees G v.val).1 = 2)).card

/-- In any finite binary network at `r` with decidable equality and adjacency, retaining
one incoming edge at each reticulation produces precisely `2^k` distinct spanning trees
rooted at `r`, where `k` is the number of reticulations. Distinct edge choices are counted
as distinct subgraphs on the fixed vertex set, not up to isomorphism.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), §3, p. 263,
https://ajc.maths.uq.edu.au/v81.p257. -/
theorem card_spanning_skeletons {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (r : V) (h : BinaryAt G r) :
    Nat.card {H : Digraph V // H ≤ G ∧ H.IsRootedTree r} = 2 ^ reticulations G r := by
  rw [Digraph.card_spanning_rootedTrees G r h.1]
  have eqv (v : {v : V // v ≠ r}) : (G.parentsOf v.val).card =
      if (degrees G v.val).1 = 2 then 2 else 1 := by
    change (degrees G v.val).1 = _
    have hv := h.2.2.2 v.val v.property
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h | h | h <;> rw [h] <;> decide
  simp_rw [eqv]
  rw [Finset.prod_ite]
  simp [reticulations]

open Classical in
/-- On distinct vertex labels `Fin n`, with a distinguished root and `k` reticulations,
these are the binary tree-child networks if `normalOnly` is false and the normal networks
if it is true. The adjacency relation is simple. All vertex labels are fixed (the root is
not assigned a predetermined label); a binary network determines its root uniquely.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), p. 258,
https://ajc.maths.uq.edu.au/v81.p257, definitions of the vertex-labeled counts. -/
abbrev LabelledNetworks (normalOnly : Bool) (k n : ℕ) :=
  {p : Fin n × Digraph (Fin n) // BinaryAt p.2 p.1 ∧ reticulations p.2 p.1 = k ∧
    TreeChild p.2 ∧ (normalOnly = true → ShortcutFree p.2)}

/-- The rooted spanning tree shapes on the fixed distinct labels `Fin n`: a root `r` and
a directed arborescence on those labels, with every vertex reachable from `r`. No bound
on outdegree is built into the index; trees with outdegree above two have no binary
completions and hence contribute zero to the restoration sum.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), §3, p. 263,
https://ajc.maths.uq.edu.au/v81.p257; indexing by all arborescences is used here. -/
abbrev LabelledArborescences (n : ℕ) :=
  {p : Fin n × Digraph (Fin n) // p.2.IsRootedTree p.1}

private abbrev Completions (normalOnly : Bool) (k n : ℕ) (t : LabelledArborescences n) :=
  {g : LabelledNetworks normalOnly k n // g.val.1 = t.val.1 ∧ t.val.2 ≤ g.val.2}

private def exchange (b : Bool) (k n : ℕ) :
    (Σ g : LabelledNetworks b k n, {h : Digraph (Fin n) // h ≤ g.val.2 ∧ h.IsRootedTree g.val.1}) ≃
    (Σ t : LabelledArborescences n, Completions b k n t) where
  toFun x := ⟨⟨(x.1.val.1, x.2.val), x.2.property.2⟩, ⟨x.1, rfl, x.2.property.1⟩⟩
  invFun x := ⟨x.2.val, ⟨x.1.val.2, x.2.property.2, x.2.property.1.symm ▸ x.1.property⟩⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨r, t⟩, ht⟩, ⟨⟨⟨s, g⟩, hg⟩, e, h⟩⟩
    change s = r at e
    subst s
    rfl

open Classical in
/-- **Exact restoration sum.** For every vertex count `n` and reticulation count `k`, for
vertex-labeled tree-child networks (`normalOnly = false`) or normal ones (`true`), multiply
the network count by `2^k`. The result is the sum over all rooted arborescences on `Fin n`
of the number of networks with the same root containing all the tree edges. This counts
actual graphs; the factor removes the two independent choices of incoming edge at each
reticulation. It also holds at `k=0` and when no graph of the requested size exists.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), §3 and §§4–5,
https://ajc.maths.uq.edu.au/v81.p257 (deletion and restoration of reticulation edges);
the uncontracted, double-counted finite sum is derived here. -/
theorem count_mul_pow_eq_skeleton_sum (normalOnly : Bool) (k n : ℕ) :
    Nat.card (LabelledNetworks normalOnly k n) * 2 ^ k =
      ∑ t : LabelledArborescences n,
        Nat.card {g : LabelledNetworks normalOnly k n //
          g.val.1 = t.val.1 ∧ t.val.2 ≤ g.val.2} := by
  classical
  have eqc := Nat.card_congr (exchange normalOnly k n)
  rw [Nat.card_sigma, Nat.card_sigma] at eqc
  have h (g : LabelledNetworks normalOnly k n) :
      Nat.card {T : Digraph (Fin n) // T ≤ g.val.2 ∧ T.IsRootedTree g.val.1} = 2^k := by
    rw [card_spanning_skeletons g.val.2 g.val.1 g.property.1, g.property.2.1]
  simpa only [h, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
    Fintype.card_eq_nat_card] using eqc

end PhylogeneticNetwork
