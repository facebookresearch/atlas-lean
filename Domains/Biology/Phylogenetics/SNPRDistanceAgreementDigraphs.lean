/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Find

/-!
# Agreement digraphs and weighted subnet prune and regraft

We represent the disjoint union of the components by a directed edge list. The root is `0`, the
nonempty taxon set is `1, …, n`, and all larger vertex names are immaterial. The root and taxa
are present even when isolated. Other vertices are exactly the endpoints of edges. Repeated
edges have multiplicity: in particular, smoothing a subdivision does not discard parallel edges.
This presentation covers every finite labelled network by numbering its internal vertices.

To list the shapes displayed at a given cut size, select the omitted edges first. Test that the
remaining subgraph is terminal for (E1)/(E2); undo all possible sequences of growth steps, then
suppress subdivision vertices and check the degree conditions. A reverse step removes one edge,
so the number of remaining edges bounds the recursion. The components of a single subgraph
are vertex-disjoint, not merely edge-disjoint.

Sources: S. Kelk, S. Linz and C. Semple, *Bounding the SNPR Distance Between Two Tree-Child
Networks Using Generalised Agreement Forests*, Electron. J. Combin. 32(3) (2025), P3.46,
§§2–5, https://doi.org/10.37236/13976.
-/

@[expose] public section

namespace Phylogenetics.SNPR

/-- A finite directed multigraph presentation by pairs `(tail, head)`. With `n` taxa, the vertex
set consists of the endpoints together with `0` (root) and `1, …, n` (leaf labels).

Sources: Kelk, Linz and Semple, §§2–3, https://doi.org/10.37236/13976. -/
abbrev Arcs := List (ℕ × ℕ)

private def vertices (n : ℕ) (g : Arcs) : List ℕ :=
  ((List.range (n + 1)) ++ g.flatMap (fun (u, v) => [u, v])).eraseDups

private def parents (g : Arcs) (v : ℕ) := (g.filter (fun e => e.2 == v)).map Prod.fst
private def children (g : Arcs) (v : ℕ) := (g.filter (fun e => e.1 == v)).map Prod.snd

private def shortPaths (g : Arcs) : ℕ → ℕ → Bool
  | 0, v => (children g v).isEmpty
  | k + 1, v => (children g v).all (shortPaths g k)

private def treeChild (vs : List ℕ) (g : Arcs) :=
  vs.all fun v => let ws := children g v
                   ws.isEmpty || ws.any fun w => (parents g w).length == 1

/-- A rooted binary tree-child network on `1, …, n`: `n > 0`, there is no directed cycle,
`0` has degrees `(0,1)`, every labelled leaf has degrees `(1,0)`, every other vertex has
degrees `(1,2)` or `(2,1)`, and each non-leaf has a child of in-degree one. A finite DAG with
this unique source is connected. Acyclicity is tested by bounding all directed walk lengths.

Sources: Kelk, Linz and Semple, §2, https://doi.org/10.37236/13976. -/
def isNetwork (n : ℕ) (g : Arcs) : Bool :=
  let vs := vertices n g
  0 < n && vs.all (shortPaths g vs.length) && treeChild vs g && vs.all fun v =>
    let i := (parents g v).length
    let o := (children g v).length
    if v == 0 then i == 0 && o == 1 else if v ≤ n then i == 1 && o == 0
    else (i == 1 && o == 2) || (i == 2 && o == 1)

private def smooth (g : Arcs) (v : ℕ) : Arcs :=
  match parents g v, children g v with
  | [a], [b] => (a, b) :: ((g.erase (a, v)).erase (v, b))
  | _, _ => g

private def reduced (n : ℕ) (g : Arcs) : Arcs :=
  ((vertices n g).filter (fun v => n < v)).foldl smooth g

-- Applied to a smoothed subgraph of a network (acyclicity is inherited). A connected
-- component with no taxon is necessarily the isolated root: every other sink is a taxon.
private def validShape (n : ℕ) (g : Arcs) : Bool :=
  (vertices n g).all fun v =>
    let i := (parents g v).length
    let o := (children g v).length
    if v == 0 then i == 0 && o ≤ 1 else if v ≤ n then i ≤ 1 && o == 0
    else (i ≤ 1 && o == 2) || (i == 2 && o == 1)

/-- For an `n`-taxon network `net` and its embedded subgraph `g`, an arc `e` of `net` can grow
`g` when its tail is outside and its head inside, and the head has in-degree zero in `g` (E1),
or degrees `(1,1)` in `g` and is a reticulation of `net` (E2).

Sources: Kelk, Linz and Semple, §3, (E1)–(E2), https://doi.org/10.37236/13976. -/
def canGrow (n : ℕ) (net g : Arcs) (e : ℕ × ℕ) : Bool :=
  let vs := vertices n g
  net.contains e && !vs.contains e.1 && vs.contains e.2 &&
    ((parents g e.2).isEmpty || ((parents g e.2).length == 1 && (children g e.2).length == 1 &&
      (parents net e.2).length == 2))

private def ungrow (n : ℕ) (net : Arcs) : ℕ → Arcs → List Arcs
  | 0, g => let d := reduced n g; if validShape n d then [d] else []
  | k + 1, g =>
    let d := reduced n g
    let here := if validShape n d then [d] else []
    here ++ g.flatMap fun e =>
      if e.1 ≤ n || !(parents g e.1).isEmpty || (children g e.1).length != 1 then []
      else let prev := g.erase e
           if canGrow n net prev e then ungrow n net k prev else []

private def cutExactly {α : Type} : List α → ℕ → List (List α)
  | xs, 0 => [xs]
  | [], _ + 1 => []
  | x :: xs, k + 1 => cutExactly xs k ++ (cutExactly xs (k + 1)).map (x :: ·)

/-- For a rooted binary network `net` on `n` taxa, enumerate embedded phylogenetic digraphs
with cut size `k`, up to subdivision (possibly with repetitions). Their weak components give
the pieces; the taxon sets partition `1, …, n`, with the exceptional isolated root allowed.
Only `0` can be a source of out-degree **one**; other sources of out-degree **two** may occur
even in its component. An embedding is a subgraph which suppresses to the given pieces;
its extension grows by (E1)/(E2) until neither applies and omits exactly `k` network edges.

Sources: Kelk, Linz and Semple, §§3–4, Proposition 7, https://doi.org/10.37236/13976. -/
def displayedAtCut (n : ℕ) (net : Arcs) (k : ℕ) : List Arcs :=
  (cutExactly net k).flatMap fun r =>
    if net.any (canGrow n net r) then [] else ungrow n net r.length r

private def sameArcs (g h : Arcs) : Bool :=
  g.length == h.length && g.all fun e => g.count e == h.count e

private def assign (g h : Arcs) : List ℕ → List ℕ → List (ℕ × ℕ) → Bool
  | [], bs, f => bs.isEmpty && sameArcs (g.map fun (u, v) =>
      (f.lookup u |>.getD u, f.lookup v |>.getD v)) h
  | u :: us, bs, f => bs.any fun v =>
    (parents g u).length == (parents h v).length &&
      (children g u).length == (children h v).length &&
      f.all (fun (a, b) => g.count (u, a) == h.count (v, b) &&
        g.count (a, u) == h.count (b, v)) && assign g h us (bs.erase v) ((u, v) :: f)

/-- Two `n`-taxon presentations are isomorphic when a bijection fixes `0, …, n` and preserves
the multiset of directed edges. The search bijects their unlabelled endpoints, pruning choices
only by degrees and edge multiplicities to already paired vertices.

Sources: Kelk, Linz and Semple, §§2–3, https://doi.org/10.37236/13976. -/
def labelledIso (n : ℕ) (g h : Arcs) : Bool :=
  g.length == h.length && (sameArcs g h ||
    assign g h ((vertices n g).filter (n < ·)) ((vertices n h).filter (n < ·))
      ((List.range (n + 1)).map fun x => (x, x)))

private def forward (g : Arcs) : ℕ → List ℕ → List ℕ
  | 0, vs => vs
  | k + 1, vs =>
    let ws := (vs ++ vs.flatMap (children g)).eraseDups
    if ws.length == vs.length then vs else forward g k ws

/-- The extra condition that the weak component containing `0` has no other source, for an
acyclic digraph on `n` taxa. Equivalently, the vertices reachable from `0` are closed under
parents. This is **not** a condition on agreement digraphs in the paper.

Sources: comparison with Kelk, Linz and Semple, §3, https://doi.org/10.37236/13976;
the stronger predicate is introduced here. -/
def uniqueRootSource (g : Arcs) : Bool :=
  let vs := forward g g.length [0]
  vs.all fun v => (parents g v).all vs.contains

/-- For rooted binary tree-child networks `g,h` on `n` taxa, there exists an agreement tree-child
digraph with respective cut sizes `a,b` if their lists of displayed shapes contain isomorphic
pieces (the entire disjoint union is matched), each non-leaf having a tree or leaf child.
`strict = false` is the published definition; `strict = true` additionally requires the root
component to have only one source.

Sources: Kelk, Linz and Semple, §§3–5, https://doi.org/10.37236/13976. -/
def agreementAtCuts (n : ℕ) (g h : Arcs) (strict : Bool) (a b : ℕ) : Bool :=
  let right := displayedAtCut n h b
  (displayedAtCut n g a).any fun d => treeChild (vertices n d) d &&
    (!strict || uniqueRootSource d) && right.any (labelledIso n d)

/-- For two rooted binary tree-child networks on `n` taxa, every agreement tree-child digraph
with cut sizes `a,b` and a unique source in its root component is admitted with the same cut
sizes when only the published root condition is imposed.

Sources: Kelk, Linz and Semple, §3 and §5, https://doi.org/10.37236/13976; derived here. -/
theorem agreementAtCuts_of_uniqueRootSource {n a b : ℕ} {g h : Arcs}
    (hw : agreementAtCuts n g h true a b = true) : agreementAtCuts n g h false a b = true := by
  simp [agreementAtCuts, Bool.and_eq_true, List.any_eq_true] at hw ⊢
  obtain ⟨d, hd, ⟨ht, _⟩, hr⟩ := hw
  exact ⟨d, hd, ht, hr⟩

private def attainable (n : ℕ) (g h : Arcs) (strict : Bool) (w : ℕ) : Bool :=
  (List.range (w + 1)).any fun a => agreementAtCuts n g h strict a (w - a)

private noncomputable def minimum (P : ℕ → Prop) : ℕ := by
  classical
  exact if ex : ∃ w, P w then Nat.find ex else 0

private theorem minimum_eq {P : ℕ → Prop} {w : ℕ} (hw : P w) (lo : ∀ j < w, ¬P j) :
    minimum P = w := by
  classical
  rw [minimum, dif_pos (show ∃ j, P j from ⟨w, hw⟩)]
  exact (Nat.find_eq_iff _).2 ⟨hw, lo⟩

/-- For two rooted binary tree-child networks on `n` taxa, the least cut-size sum among all
agreement tree-child digraphs. `strict = false` gives `m_tc`; `true` restricts the root component
to a single source. The natural-valued minimum defaults to zero if the family is empty.

Sources: Kelk, Linz and Semple, §5, https://doi.org/10.37236/13976. -/
noncomputable def agreementMinimum (n : ℕ) (g h : Arcs) (strict : Bool := false) : ℕ :=
  minimum fun w => attainable n g h strict w = true

private def subdivide (g : Arcs) (e : ℕ × ℕ) (z : ℕ) : Arcs :=
  (e.1, z) :: (z, e.2) :: g.erase e

-- The inverse of SNPR− is SNPR+: subdivide two edges and add the new reticulation arc.
private def deletesReticulation (n : ℕ) (g h : Arcs) : Prop :=
  ∃ e ∈ g, (parents g e.1).length = 1 ∧ (children g e.1).length = 2 ∧
    (parents g e.2).length = 2 ∧ (children g e.2).length = 1 ∧
    labelledIso n (smooth (smooth (g.erase e) e.1) e.2) h = true

private def movesTail (n : ℕ) (g h : Arcs) : Prop :=
  ∃ e ∈ g, (parents g e.1).length = 1 ∧ (children g e.1).length = 2 ∧
    let pruned := smooth (g.erase e) e.1
    ∃ f ∈ pruned, ∃ z, z ∉ vertices n pruned ∧
      f.1 ∉ forward pruned pruned.length [e.2] ∧
      labelledIso n ((z, e.2) :: subdivide pruned f z) h = true

/-- Between tree-child networks `g,h` on `n` taxa, a tree-child SNPR sequence of total weight
`w`: start at an isomorphic presentation at weight zero; at each step stay in the class, either
delete a tree-to-reticulation arc and suppress its endpoints, do the inverse insertion (weight
one), or prune at a tree vertex, suppress it, and reattach to a subdivision of an edge not
below the pruned head (weight two). All comparisons fix the root and leaf labels.

Sources: Kelk, Linz and Semple, §5 (SNPR⁻, SNPR⁺, SNPR±), https://doi.org/10.37236/13976. -/
inductive Sequence (n : ℕ) (g : Arcs) : Arcs → ℕ → Prop where
  | nil {h} : isNetwork n g = true → labelledIso n g h = true → Sequence n g h 0
  | reticulation {h j w} : Sequence n g h w → isNetwork n j = true →
      (deletesReticulation n h j ∨ deletesReticulation n j h) → Sequence n g j (w + 1)
  | regraft {h j w} : Sequence n g h w → isNetwork n j = true →
      movesTail n h j → Sequence n g j (w + 2)

/-- For rooted binary tree-child networks `g,h` on the same `n` taxa, the minimum total weight
of a tree-child SNPR sequence from `g` to `h`; the natural-valued minimum defaults to zero
when there is no such sequence.

Sources: Kelk, Linz and Semple, §5, https://doi.org/10.37236/13976. -/
noncomputable def distance (n : ℕ) (g h : Arcs) : ℕ := minimum (Sequence n g h)

/-- The two five-leaf networks formed from the common digraph `0 → t → u → p`, `t → C`, `u → D`,
`p → A,h`, `q → B,h`, `h → H`. For `false`, subdivide `u → p`; for `true`, subdivide `0 → t`.
In either case add an arc from the new vertex to `q`. The taxa `A,B,C,D,H` are `1,…,5`.

Sources: original example for the definitions of Kelk, Linz and Semple, §§3–5,
https://doi.org/10.37236/13976. -/
def fiveLeafNetwork (above : Bool) : Arcs :=
  let common : Arcs := [(6, 3), (6, 7), (7, 4), (8, 1), (8, 10), (9, 2), (9, 10), (10, 5)]
  if above then [(0, 11), (11, 6), (11, 9), (7, 8)] ++ common
  else [(0, 6), (7, 11), (11, 8), (11, 9)] ++ common

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
/-- Both five-leaf presentations are binary tree-child networks. Over the published agreement
tree-child digraphs their minimum cut-size sum is two; imposing a unique source in the root
component changes it to four. This distinguishes the definitions, not the truth of Theorem 1.

Sources: original finite example using Kelk, Linz and Semple, §§3–5,
https://doi.org/10.37236/13976. -/
theorem fiveLeaf_separation :
    isNetwork 5 (fiveLeafNetwork false) = true ∧ isNetwork 5 (fiveLeafNetwork true) = true ∧
    agreementMinimum 5 (fiveLeafNetwork false) (fiveLeafNetwork true) false = 2 ∧
    agreementMinimum 5 (fiveLeafNetwork false) (fiveLeafNetwork true) true = 4 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · apply minimum_eq (w := 2)
    · decide +kernel
    · intro j hj
      have h : j = 0 ∨ j = 1 := by omega
      rcases h with rfl | rfl <;> decide +kernel
  · apply minimum_eq (w := 4)
    · decide +kernel
    · intro j hj
      have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

end Phylogenetics.SNPR
