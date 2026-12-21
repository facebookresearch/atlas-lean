/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import MathlibExt.Combinatorics.SimpleGraph.WeightedVertexCover
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.Dist
import Mathlib.Data.Finset.Max

/-!
# Strong metric generators and leaf landmarks

Extend the ordered geodesic interval between two vertices until neither endpoint can be
moved farther away from the other. Only the endpoints strongly resolve this maximal pair,
but both endpoints strongly resolve the original pair. This converts constraints on all
pairs into constraints on the edges of one graph, including repeated-separation constraints.
-/

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- **Strong resolvers of a pair of vertices.** A landmark $w$ strongly resolves $x, y$ if
one of the two lies on a shortest path from $w$ to the other. This distance formulation is
used for connected graphs; a resolving set is required to distinguish only distinct pairs.

Source: A. Sebő and E. Tannier, *On Metric Generators of Graphs* (2004),
[§2, p. 386](https://pagesperso.g-scop.grenoble-inp.fr/~seboa/sebo_files/papers/mathsofor04st.pdf#page=4),
for the definition: a landmark strongly resolves a pair if one vertex lies on a shortest path
from the landmark to the other. -/
@[expose] public def strongResolvers (x y : V) : Set V := {w |
  G.dist w x + G.dist x y = G.dist w y ∨ G.dist w y + G.dist x y = G.dist w x}

/-- **Strong resolving graph on the original vertex set.** Distinct vertices $u, v$ are
adjacent when each is maximally distant from the other: no neighbor of either one is
farther from the opposite endpoint. Vertices with no such partner are kept as isolates.

Source: Oellermann and Peters-Fransen (2007), as described by Kuziak, Yero and
Rodríguez-Velázquez,
[*Strong metric dimension of rooted product graphs*, §1, p. 2, footnote 2](https://arxiv.org/pdf/1309.0643#page=2).
Oellermann and Peters-Fransen keep all original vertices, including isolates, as does this
definition.
Kuziak et al. instead delete the isolates to obtain the graph on the boundary. -/
@[expose] public def strongResolvingGraph : SimpleGraph V where
  Adj x y := x ≠ y ∧ (∀ u, G.Adj x u → G.dist u y ≤ G.dist x y) ∧
    ∀ v, G.Adj y v → G.dist v x ≤ G.dist y x
  symm := ⟨fun _ _ ⟨ne, h, k⟩ => ⟨ne.symm, k, h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Strong resolving set of landmarks.** Every distinct pair must have a landmark in the
set whose two distances differ by the full distance between the pair. Unlike ordinary
resolution, merely giving the vertices different distance vectors is not sufficient.

Source: A. Sebő and E. Tannier, *On Metric Generators of Graphs* (2004),
[§2, p. 386](https://pagesperso.g-scop.grenoble-inp.fr/~seboa/sebo_files/papers/mathsofor04st.pdf#page=4),
for a strong metric generator of a connected graph: each distinct pair has a landmark whose
shortest path to one endpoint passes through the other. -/
@[expose] public def IsStrongResolvingSet (S : Set V) : Prop :=
  ∀ x y : V, x ≠ y → ∃ w ∈ S, w ∈ G.strongResolvers x y

private lemma first {x y : V} (hc : G.Connected) (ne : x ≠ y) :
    ∃ z, G.Adj x z ∧ G.dist x y = G.dist z y + 1 := by
  obtain ⟨p, h⟩ := hc.exists_walk_length_eq_dist x y
  cases p with
  | nil => exact (ne rfl).elim
  | @cons _ z _ e p =>
    refine ⟨z, e, ?_⟩
    simpa [Walk.length_cons, length_eq_dist_of_subwalk h (p.isSubwalk_cons e)] using h.symm

private lemma unextendible {x y w : V} (hc : G.Connected)
    (maximal : ∀ z, G.Adj x z → G.dist z y ≤ G.dist x y)
    (eq : G.dist w x + G.dist x y = G.dist w y) : w = x := by
  by_contra ne; obtain ⟨z, adj, close⟩ := first G hc (Ne.symm ne)
  have le := maximal z adj; have tri := hc.dist_triangle (u := w) (v := z) (w := y)
  rw [@dist_comm _ G x w, @dist_comm _ G z w] at close; omega

/-- **Only the endpoints strongly resolve a mutually maximally distant pair.** If $u, v$
form an edge of the strong resolving graph of a connected graph, their complete set of
strong resolvers is exactly $\{u, v\}$. This direction does not require a finite graph.

Source: Cáceres and Pelayo, *Metric Locations in Pseudotrees*,
[Lemma 21 and proof, p. 16](https://arxiv.org/pdf/2307.13403v2#page=16), for the endpoint
obstruction. The equality includes the converse that both endpoints work. -/
public theorem strongResolvers_of_maximal (hc : G.Connected) {u v : V}
    (adj : G.strongResolvingGraph.Adj u v) : G.strongResolvers u v = {u, v} := by
  ext w; constructor
  · rintro (hw | hw)
    · exact .inl (unextendible G hc adj.2.1 hw)
    · rw [@dist_comm _ G u v] at hw; exact .inr (unextendible G hc adj.2.2 hw)
  · rintro (rfl | h)
    · exact .inl (by simp)
    · obtain rfl : w = v := h; exact .inr (by simp [dist_comm])

private abbrev spans (x y a b : V) := G.dist a b = G.dist a x + G.dist x y + G.dist y b

private lemma span_swap {x y a b : V} (h : spans G x y a b) : spans G y x b a := by
  unfold spans at *
  rw [@dist_comm _ G b a, @dist_comm _ G b y, @dist_comm _ G y x, @dist_comm _ G x a]; omega

private lemma span_step (hc : G.Connected) {x y a b z : V} (h : spans G x y a b)
    (edge : G.Adj a z) (more : G.dist a b < G.dist z b) : spans G x y z b := by
  have hzx := hc.dist_triangle (u := z) (v := a) (w := x)
  rw [dist_eq_one_iff_adj.mpr edge.symm] at hzx
  have hi := hc.dist_triangle (u := z) (v := x) (w := b)
  have hy := hc.dist_triangle (u := x) (v := y) (w := b)
  unfold spans at *; omega

/-- **Every distinct pair extends to a mutually maximally distant pair.** In a finite connected
simple graph, for every distinct pair $x, y$ there are endpoints $a, b$ of a geodesic running
through $x, y$ in that order
such that $a, b$ are mutually maximally distant. In particular both strongly resolve $x, y$.

Source: Oellermann and Peters-Fransen's vertex-cover reduction, restated by Kuziak, Yero
and Rodríguez-Velázquez, [Theorem 1, p. 3](https://arxiv.org/pdf/1309.0643#page=3).
The ordered distance equality here is obtained by maximizing the length of an extension. -/
public theorem exists_maximal_geodesic_extension [Finite V] (hc : G.Connected) {x y : V}
    (ne : x ≠ y) : ∃ a b : V, G.strongResolvingGraph.Adj a b ∧
      G.dist a b = G.dist a x + G.dist x y + G.dist y b := by
  classical
  let _ := Fintype.ofFinite V
  let P := Finset.univ.filter (fun p : V × V => spans G x y p.1 p.2)
  have mem {i j : V} : (i, j) ∈ P ↔ spans G x y i j := by simp [P]
  obtain ⟨⟨a, b⟩, good, best⟩ := Finset.exists_max_image P (fun p => G.dist p.1 p.2)
    ⟨(x, y), mem.mpr (by simp [spans])⟩
  have h := mem.mp good
  have pos := hc.pos_dist_of_ne ne
  have ab : a ≠ b := by rintro rfl; have eq := h; unfold spans at eq; rw [dist_self] at eq; omega
  refine ⟨a, b, ⟨ab, ?_, ?_⟩, h⟩
  · intro z edge; by_contra! more
    exact more.not_ge (best (z, b) (mem.mpr (span_step G hc h edge more)))
  · intro z edge; by_contra! more
    have hz := span_step G hc (span_swap G h) edge more
    have le := best (a, z) (mem.mpr (span_swap G hz)); change G.dist a z ≤ G.dist a b at le
    rw [@dist_comm _ G a z, @dist_comm _ G a b] at le; omega

private lemma extreme (hc : G.Connected) {x y a b : V} (h : spans G x y a b) :
    G.dist a x + G.dist x y = G.dist a y ∧ G.dist b y + G.dist x y = G.dist b x := by
  have p := hc.dist_triangle (u := a) (v := x) (w := y)
  have q := hc.dist_triangle (u := a) (v := y) (w := b)
  have r := hc.dist_triangle (u := a) (v := x) (w := b)
  have s := hc.dist_triangle (u := x) (v := y) (w := b)
  rw [@dist_comm _ G b y, @dist_comm _ G b x]; unfold spans at h; omega

/-- **Strong resolving sets are exactly vertex covers of the strong resolving graph.**
For every finite connected simple graph the same subsets serve on both sides, not just
sets of minimum size. Thus this equivalence also preserves arbitrary costs on landmarks.

Source: Oellermann and Peters-Fransen (2007), as restated by Kuziak, Yero and Rodríguez-Velázquez,
[Theorem 1, p. 3](https://arxiv.org/pdf/1309.0643#page=3), for the equivalence of the sets
themselves.
Their [§1, p. 2, footnote 2](https://arxiv.org/pdf/1309.0643#page=2) identifies the full-vertex
convention used here as Oellermann and Peters-Fransen's; the extra isolates impose no cover
constraint. -/
public theorem isStrongResolvingSet_iff_vertexCover [Finite V] (hc : G.Connected) (S : Set V) :
    G.IsStrongResolvingSet S ↔ G.strongResolvingGraph.IsVertexCover S := by
  constructor
  · intro h a b he; obtain ⟨w, hw, hit⟩ := h a b he.1
    rw [strongResolvers_of_maximal G hc he] at hit
    exact (Set.mem_insert_iff.mp hit).elim (fun eq => .inl (eq ▸ hw))
      (fun e => .inr ((Set.mem_singleton_iff.mp e) ▸ hw))
  · intro cover x y ne; obtain ⟨a, b, edge, h⟩ := exists_maximal_geodesic_extension G hc ne
    exact (cover edge).elim (fun ha => ⟨a, ha, .inl (extreme G hc h).1⟩)
      (fun hb => ⟨b, hb, .inr (extreme G hc h).2⟩)

/-- **Minimum strong landmark cost as a maximum independent-set problem.** In a finite
connected graph, with costs in a linearly ordered additive commutative group whose addition is
compatible with the order, the least cost of a strong resolving set equals the cost of all
vertices minus the maximum independent-set weight of the strong resolving graph. Costs may be
negative, and a least-cost set actually exists.

Source: Oellermann and Peters-Fransen's vertex-cover characterization, restated in
Kuziak, Yero and Rodríguez-Velázquez, [Theorem 1, p. 3](https://arxiv.org/pdf/1309.0643#page=3).
The cost identity uses weighted independent-set/vertex-cover complementation. -/
public theorem least_strong_cost [Fintype V] [DecidableEq V]
    [DecidableRel G.strongResolvingGraph.Adj]
    {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] (hc : G.Connected)
    (cost : V → R) : IsLeast {z : R | ∃ W : Finset V, G.IsStrongResolvingSet (W : Set V) ∧
      ∑ w ∈ W, cost w = z} ((∑ w, cost w) - G.strongResolvingGraph.maxIndepWeight cost) := by
  let H := G.strongResolvingGraph
  have identity := H.maxIndepWeight_eq_total_sub_minVertexCoverWeight cost
  have val : (∑ w, cost w) - H.maxIndepWeight cost = H.minVertexCoverWeight cost := by
    rw [identity, sub_sub_cancel]
  rw [val]; constructor
  · obtain ⟨W, hw, eq⟩ := Finset.exists_mem_eq_inf'
      (show H.vertexCoverFinsets.Nonempty from ⟨Finset.univ, by simp⟩) (fun U => ∑ w ∈ U, cost w)
    exact ⟨W, (isStrongResolvingSet_iff_vertexCover G hc _).mpr ((H.mem_vertexCoverFinsets).mp hw),
      eq.symm⟩
  · rintro z ⟨W, hw, rfl⟩
    have cover := (isStrongResolvingSet_iff_vertexCover G hc _).mp hw
    exact Finset.inf'_le _ (H.mem_vertexCoverFinsets.mpr cover)

/-- **Repeated strong separation reduces to the same maximal pairs.** Given a finite set
of landmarks $W$ in a finite connected graph, at least $k$ landmarks strongly resolve every
distinct pair exactly when at least $k$ endpoints of every edge of the strong resolving
graph belong to $W$. In a graph with at least two vertices this cannot hold for $k>2$.

Source: Oellermann and Peters-Fransen's one-witness cover theorem, as stated in Kuziak, Yero and
Rodríguez-Velázquez, [Theorem 1, p. 3](https://arxiv.org/pdf/1309.0643#page=3). The reduction for
every $k$ is deduced here: only the endpoints strongly resolve a maximal pair, and both strongly
resolve each pair on its extended geodesic. -/
public theorem strong_separation_count_iff [Finite V] [DecidableEq V] (hc : G.Connected)
    (W : Finset V) (k : ℕ) :
    (∀ x y, x ≠ y → k ≤ (W.filter (fun w => G.dist w x + G.dist x y = G.dist w y ∨
      G.dist w y + G.dist x y = G.dist w x)).card) ↔
    ∀ u v, G.strongResolvingGraph.Adj u v → k ≤ (W ∩ {u, v}).card := by
  classical
  let hits (x y : V) := W.filter (fun w => G.dist w x + G.dist x y = G.dist w y ∨
    G.dist w y + G.dist x y = G.dist w x)
  have mem (x y w : V) : w ∈ hits x y ↔ w ∈ W ∧ w ∈ G.strongResolvers x y := Finset.mem_filter
  constructor
  · intro all u v uv; have eq : hits u v = W ∩ {u, v} := by
      ext w; rw [mem, strongResolvers_of_maximal G hc uv]; simp
    exact eq ▸ all u v uv.1
  · intro test x y ne; obtain ⟨u, v, uv, e⟩ := exists_maximal_geodesic_extension G hc ne
    apply (test u v uv).trans; apply Finset.card_le_card; intro w hw
    obtain ⟨member, pair⟩ := Finset.mem_inter.mp hw; apply (mem ..).mpr; refine ⟨member, ?_⟩
    rcases Finset.mem_insert.mp pair with rfl | h
    · exact .inl (extreme G hc e).1
    · obtain rfl := Finset.mem_singleton.mp h; exact .inr (extreme G hc e).2

/-- **Single-failure strong landmark sets are precisely those containing the boundary.**
In a finite connected graph, erasing any one vertex from the landmark set $S$ while leaving
the graph unchanged preserves strong resolution exactly when $S$ contains both endpoints
of every edge of the strong resolving graph. Thus the union of those endpoints is the
unique inclusion-minimal such deployment.

Sources:
- Krishnan and Rajan, *Fault-tolerant strong metric dimension of graphs*, as stated by
  Krishnan and Jose,
  [Lemma 1.1, p. 2](https://gjom.org/index.php/gjom/article/download/5314/922#page=2), for
  necessity: a deployment surviving each single landmark erasure contains both endpoints of every
  mutually maximally distant pair.
- Oellermann and Peters-Fransen's cover theorem, as stated in Kuziak, Yero and
  Rodríguez-Velázquez,
  [Theorem 1, p. 3](https://arxiv.org/pdf/1309.0643#page=3). The converse is deduced here: when
  both endpoints are present, deleting one landmark still covers every edge. -/
public theorem strong_after_erasure_iff [Finite V] (hc : G.Connected) (S : Set V) :
    (∀ w, G.IsStrongResolvingSet (S \ {w})) ↔
      ∀ u v, G.strongResolvingGraph.Adj u v → u ∈ S ∧ v ∈ S := by
  simp_rw [isStrongResolvingSet_iff_vertexCover G hc]; constructor
  · intro h u v e
    have a := h v e; have b := h u e
    exact ⟨a.elim (·.1) (fun z => (z.2 rfl).elim), b.elim (fun z => (z.2 rfl).elim) (·.1)⟩
  · intro h t u v e; have uv := h u v e; by_cases eq : u = t
    · exact .inr ⟨uv.2, fun vt => e.1 (eq.trans (Set.mem_singleton_iff.mp vt).symm)⟩
    · exact .inl ⟨uv.1, eq⟩

private lemma unique_closer (T : G.IsTree) {x y z w : V} (e : G.Adj x z) (f : G.Adj x w)
    (hz : G.dist x y = G.dist z y + 1) (hw : G.dist x y = G.dist w y + 1) : z = w := by
  obtain ⟨p, hp⟩ := T.connected.exists_walk_length_eq_dist z y
  obtain ⟨q, hq⟩ := T.connected.exists_walk_length_eq_dist w y
  have pp := (p.cons e).isPath_of_length_eq_dist (by rw [Walk.length_cons, hp, hz])
  have qq := (q.cons f).isPath_of_length_eq_dist (by rw [Walk.length_cons, hq, hw])
  have eq := (T.existsUnique_path x y).unique pp qq
  simpa using congrArg (fun l : G.Walk x y => l.getVert 1) eq

private lemma tree_maximal (T : G.IsTree) {x y : V} (ne : x ≠ y) :
    (∀ u, G.Adj x u → G.dist u y ≤ G.dist x y) ↔ ∃! u, G.Adj x u := by
  obtain ⟨z, e, hz⟩ := first G T.connected ne
  constructor
  · intro maximal; refine ⟨z, e, fun u eu => ?_⟩
    have diff := T.dist_eq_dist_add_one_of_adj y eu; have le := maximal u eu
    rw [@dist_comm _ G y x, @dist_comm _ G y u] at diff; exact unique_closer G T eu e (by omega) hz
  · rintro ⟨u, eu, unique⟩ w ew; have eq := (unique w ew).trans (unique z e).symm
    rw [eq, hz]; omega

/-- **In a tree the strong resolving graph is a clique on the leaves plus isolates.** Two
vertices of a locally finite tree are adjacent in the strong resolving graph exactly when they
are distinct and both have degree one. On finite trees the geodesic extension theorem therefore
supplies leaf endpoints on both sides of every distinct pair.

Sources:
- A. Sebő and E. Tannier, *On Metric Generators of Graphs* (2004),
  [§2, Theorem 3 and proof, p. 386](https://pagesperso.g-scop.grenoble-inp.fr/~seboa/sebo_files/papers/mathsofor04st.pdf#page=4),
  for the leaf-to-leaf path argument.
- Cáceres and Pelayo, [proof of Theorem 25, p. 17](https://arxiv.org/pdf/2307.13403v2#page=17),
  identify the mutually maximally distant pairs as pairs of distinct leaves. The adjacency
  equivalence here only needs local finiteness; the extension to leaf endpoints uses a finite
  tree. -/
public theorem strongResolvingGraph_tree_adj [G.LocallyFinite] (T : G.IsTree) (x y : V) :
    G.strongResolvingGraph.Adj x y ↔ x ≠ y ∧ G.degree x = 1 ∧ G.degree y = 1 := by
  by_cases ne : x = y
  · subst y; simp
  · change (_ ∧ _ ∧ _) ↔ _; rw [tree_maximal G T ne, tree_maximal G T (Ne.symm ne)]
    simp only [degree_eq_one_iff_existsUnique_adj]

/-- **Strong landmark sets on a tree omit at most one leaf.** In a finite tree this
condition is both necessary and sufficient, regardless of the internal vertices selected.
For a tree with at least two vertices, a minimum set consists of the leaves except one.

Source: A. Sebő and E. Tannier, *On Metric Generators of Graphs* (2004),
[§2, Theorem 3 and proof, p. 386](https://pagesperso.g-scop.grenoble-inp.fr/~seboa/sebo_files/papers/mathsofor04st.pdf#page=4).
Each path between two leaves forces at least one of them to belong to a strong generator;
conversely every path extends to a leaf pair. These two observations give this criterion for all
sets, not just the minimum ones. -/
public theorem tree_strong_iff_missing_leaves_subsingleton [Finite V] [G.LocallyFinite]
    (T : G.IsTree) (S : Set V) :
    G.IsStrongResolvingSet S ↔ ({x | G.degree x = 1} \ S).Subsingleton := by
  rw [isStrongResolvingSet_iff_vertexCover G T.connected]; constructor
  · intro h a ha b hb; by_contra ne
    exact (h ((strongResolvingGraph_tree_adj G T a b).mpr ⟨ne, ha.1, hb.1⟩)).elim ha.2 hb.2
  · intro one a b edge; obtain ⟨ne, ha, hb⟩ := (strongResolvingGraph_tree_adj G T a b).mp edge
    by_contra! miss; exact ne (one ⟨ha, miss.1⟩ ⟨hb, miss.2⟩)

/-- **Doubly resolving landmark set.** Two landmarks doubly resolve $x, y$ if the difference
of their distances from $x$ is not the difference of their distances from $y$. The equality
is tested by cross-addition, avoiding truncated subtraction of natural distances. For every
distinct pair of vertices there must exist two landmarks in $S$ passing this test; they may
depend on the pair.

Source: Cáceres, Hernando, Mora, Pelayo, Puertas, Seara and Wood,
[*On the metric dimension of Cartesian products of graphs*, §4, p. 4](https://arxiv.org/pdf/math/0507527v3#page=4),
for the unequal distance differences on a graph with at least two vertices. The cross-addition
formulation extends vacuously to a singleton. -/
@[expose] public def IsDoublyResolvingSet (S : Set V) : Prop :=
  ∀ x y : V, x ≠ y → ∃ a ∈ S, ∃ b ∈ S, G.dist a x + G.dist b y ≠ G.dist a y + G.dist b x

/-- **Every doubly resolving set contains every leaf.** A leaf and its unique neighbor have
distance vectors differing by a fixed offset at every landmark other than the leaf itself.
This necessity holds in any connected locally finite simple graph, not only in trees.

Source: Cáceres et al., *On the metric dimension of Cartesian products of graphs*,
[Lemma 9.1 and proof, p. 19](https://arxiv.org/pdf/math/0507527v3#page=19), for the tree case.
The leaf argument also applies in connected graphs. -/
public theorem leaf_mem_of_doublyResolving [G.LocallyFinite] (hc : G.Connected) {S : Set V}
    (hs : G.IsDoublyResolvingSet S) {x : V} (leaf : G.degree x = 1) : x ∈ S := by
  obtain ⟨y, edge, uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp leaf
  obtain ⟨a, ha, b, hb, dist⟩ := hs x y edge.ne; by_contra miss
  have off {w : V} (mem : w ∈ S) : G.dist w x = G.dist w y + 1 := by
    obtain ⟨z, adj, eq⟩ := first G hc (show x ≠ w from fun e => miss (e ▸ mem))
    rw [uniq z adj, @dist_comm _ G x w, @dist_comm _ G y w] at eq; exact eq
  exact dist (by rw [off ha, off hb]; omega)

/-- **Doubly resolving sets of a tree are exactly the supersets of its leaves.** On a finite tree, a
set doubly resolves every distinct pair exactly when it contains every degree-one vertex. For any
distinct pair $x, y$, two leaf landmarks on an extended geodesic give opposite distance differences,
namely $d(x, y)$ and $-d(x, y)$. Thus the leaf set is the unique minimum doubly resolving set.

Source: Cáceres, Hernando, Mora, Pelayo, Puertas, Seara and Wood,
[*On the metric dimension of Cartesian products of graphs*, Lemma 9.1 and proof, p. 19](https://arxiv.org/pdf/math/0507527v3#page=19).
Their proof forces every leaf and shows the leaves suffice, giving the criterion for all sets. The
one-vertex case here follows vacuously. -/
public theorem tree_doublyResolving_iff_leaves [Finite V] [G.LocallyFinite] (T : G.IsTree)
    (S : Set V) : G.IsDoublyResolvingSet S ↔ {x | G.degree x = 1} ⊆ S := by
  refine ⟨fun h _ hx => leaf_mem_of_doublyResolving G T.connected h hx, ?_⟩
  intro leaves x y ne; obtain ⟨a, b, edge, h⟩ := exists_maximal_geodesic_extension G T.connected ne
  have deg := (strongResolvingGraph_tree_adj G T a b).mp edge
  obtain ⟨le, ri⟩ := extreme G T.connected h; have pos := T.connected.pos_dist_of_ne ne
  exact ⟨a, leaves deg.2.1, b, leaves deg.2.2, by omega⟩

private lemma coord_bound (hc : G.Connected) (x y w : V) :
    Nat.dist (G.dist w x) (G.dist w y) ≤ G.dist x y := by
  have p := hc.dist_triangle (u := w) (v := x) (w := y)
  have q := hc.dist_triangle (u := w) (v := y) (w := x); rw [@dist_comm _ G y x] at q
  unfold Nat.dist; omega

private lemma coord_eq (x y w : V) :
    Nat.dist (G.dist w x) (G.dist w y) = G.dist x y ↔ w ∈ G.strongResolvers x y := by
  change _ ↔ _ ∨ _; unfold Nat.dist; omega

/-- **Exact distance reconstruction from strong landmarks.** A finite landmark set in a
connected graph is a strong resolving set precisely when its distance coordinates preserve
all graph distances in the sup metric. The formula takes the maximum of the absolute
differences of the landmark coordinates; the supremum over an empty set is zero.

Source: A. Sebő and E. Tannier, *On Metric Generators of Graphs* (2004),
[§2, p. 386](https://pagesperso.g-scop.grenoble-inp.fr/~seboa/sebo_files/papers/mathsofor04st.pdf#page=4),
for strong resolution by a landmark on an extended shortest path. The displayed maximum-coordinate
identity is deduced here from their criterion and the triangle inequality. -/
public theorem strong_iff_distance_coordinates (hc : G.Connected) (W : Finset V) :
    G.IsStrongResolvingSet (W : Set V) ↔ ∀ x y : V,
      W.sup (fun w => Nat.dist (G.dist w x) (G.dist w y)) = G.dist x y := by
  constructor
  · intro h x y; apply le_antisymm (Finset.sup_le fun w _ => coord_bound G hc x y w)
    by_cases eq : x = y
    · subst y; simp
    · obtain ⟨w, hw, hits⟩ := h x y eq
      rw [← (coord_eq G x y w).mpr hits]
      exact Finset.le_sup (f := fun t => Nat.dist (G.dist t x) (G.dist t y)) hw
  · intro h x y ne; have pos := hc.pos_dist_of_ne ne
    have non : W.Nonempty := by by_contra! empty; simpa [empty] using (h x y).ge.trans_lt' pos
    obtain ⟨w, hw, eq⟩ := Finset.exists_mem_eq_sup W non
      (fun w => Nat.dist (G.dist w x) (G.dist w y))
    exact ⟨w, hw, (coord_eq G x y w).mp (eq.symm.trans (h x y))⟩

/-- **In a tree, double resolution is equivalent to surviving one strong-landmark failure.**
On a finite tree these two requirements on a landmark set coincide: both are equivalent
to containing every leaf. This includes the one-vertex tree, which has no pairs to resolve.

Sources:
- Cáceres et al., [Lemma 9.1 and proof, p. 19](https://arxiv.org/pdf/math/0507527v3#page=19), for
  doubly resolving by the leaves.
- Sebő and Tannier,
  [§2, Theorem 3 and proof, p. 386](https://pagesperso.g-scop.grenoble-inp.fr/~seboa/sebo_files/papers/mathsofor04st.pdf#page=4),
  for strong generators of trees.
- Krishnan and Rajan, as stated in Krishnan and Jose,
  [Lemma 1.1, p. 2](https://gjom.org/index.php/gjom/article/download/5314/922#page=2), for the
  necessity of including both endpoints of every maximal pair after accounting for failures. The
  equivalence here follows from the two leaf criteria; it does not hold on all graphs. -/
public theorem tree_doubly_iff_strong_after_erasure [Finite V] [G.LocallyFinite] (T : G.IsTree)
    (S : Set V) : G.IsDoublyResolvingSet S ↔ ∀ w, G.IsStrongResolvingSet (S \ {w}) := by
  rw [tree_doublyResolving_iff_leaves G T, strong_after_erasure_iff G T.connected]; constructor
  · intro h x y e; have p := (strongResolvingGraph_tree_adj G T x y).mp e
    exact ⟨h p.2.1, h p.2.2⟩
  · intro h x leaf; obtain ⟨v, adj, _⟩ := degree_eq_one_iff_existsUnique_adj.mp leaf
    let _ : Nontrivial V := ⟨x, v, adj.ne⟩
    obtain ⟨a, b, ab, la, lb⟩ := T.exists_ne_and_degree_eq_one
    by_cases xa : x = a
    · subst a; exact (h x b ((strongResolvingGraph_tree_adj G T x b).mpr ⟨ab, leaf, lb⟩)).1
    · exact (h x a ((strongResolvingGraph_tree_adj G T x a).mpr ⟨xa, leaf, la⟩)).1

section Bases

variable [Fintype V] [DecidableEq V] [G.LocallyFinite] [Nontrivial V]
private abbrev tips := Finset.univ.filter (fun x => G.degree x = 1)

private lemma fit (T : G.IsTree) (W : Finset V) : G.IsStrongResolvingSet (W : Set V) ↔
    ∃ r ∈ tips G, (tips G).erase r ⊆ W := by
  classical
  rw [tree_strong_iff_missing_leaves_subsingleton G T]; constructor
  · intro h; by_cases all : tips G ⊆ W
    · obtain ⟨a, _, _, la, _⟩ := T.exists_ne_and_degree_eq_one
      exact ⟨a, by simp [tips, la], (Finset.erase_subset ..).trans all⟩
    · obtain ⟨r, mem, miss⟩ := Finset.not_subset.mp all
      refine ⟨r, mem, fun x hx => ?_⟩; by_contra nx
      obtain ⟨ne, deg⟩ := Finset.mem_erase.mp hx
      exact ne (h (x := x) (y := r) ⟨(Finset.mem_filter.mp deg).2, nx⟩
        ⟨(Finset.mem_filter.mp mem).2, miss⟩)
  · rintro ⟨r, _, sub⟩ a ha b hb
    have only (x : V) (hx : x ∈ ({v | G.degree v = 1} \ (W : Set V))) : x = r := by
      by_contra ne; exact hx.2 (sub (Finset.mem_erase.mpr ⟨ne, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hx.1⟩⟩))
    exact (only a ha).trans (only b hb).symm

/-- **All minimum strong landmark sets of a tree.** On a finite tree with at least two
vertices, a set is a strong generator of minimum cardinality exactly when it consists of
all the leaves but one. Its cardinality is the leaf count minus one, and each choice of
omitted leaf gives a basis.

Source: A. Sebő and E. Tannier, *On Metric Generators of Graphs* (2004),
[§2, Theorem 3 and proof, p. 386](https://pagesperso.g-scop.grenoble-inp.fr/~seboa/sebo_files/papers/mathsofor04st.pdf#page=4),
for the minimum strong generators obtained by omitting one leaf. The proof that at most one leaf
may be missing and that any such leaf choice suffices gives the stated equivalence for all minimum
sets. -/
public theorem tree_minimum_strong_iff (T : G.IsTree) (W : Finset V) :
    let L := Finset.univ.filter (fun x => G.degree x = 1)
    (G.IsStrongResolvingSet (W : Set V) ∧ ∀ U : Finset V, G.IsStrongResolvingSet (U : Set V) →
      W.card ≤ U.card) ↔ ∃ r ∈ L, W = L.erase r := by
  constructor
  · rintro ⟨strong, least⟩; obtain ⟨r, lr, sub⟩ := (fit G T W).mp strong
    have ok := (fit G T ((tips G).erase r)).mpr ⟨r, lr, fun _ h => h⟩
    exact ⟨r, lr, (Finset.eq_of_subset_of_card_le sub (least _ ok)).symm⟩
  · rintro ⟨r, hr, rfl⟩; refine ⟨(fit G T _).mpr ⟨r, hr, fun _ h => h⟩, fun U ok => ?_⟩
    obtain ⟨s, hs, sub⟩ := (fit G T U).mp ok; have le := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem hs] at le; rwa [Finset.card_erase_of_mem hr]

/-- **Minimum-cost strong landmarks on a tree.** On a finite tree with at least two vertices, with
nonnegative integer landmark costs, a cheapest strong generator is obtained by omitting a most
expensive leaf and taking every other leaf. Its cost plus the cost of the omitted leaf is the total
leaf cost. Zero costs and ties are allowed, so uniqueness of an optimum is not asserted.

Source: A. Sebő and E. Tannier, *On Metric Generators of Graphs* (2004),
[§2, Theorem 3 and proof, p. 386](https://pagesperso.g-scop.grenoble-inp.fr/~seboa/sebo_files/papers/mathsofor04st.pdf#page=4),
for the unweighted tree generators. The cost formula is deduced here: costs are nonnegative, and
omitting a leaf of maximum cost minimizes the cost of the remaining leaves. -/
public theorem tree_minimum_strong_cost (T : G.IsTree) (cost : V → ℕ) :
    let L := Finset.univ.filter (fun x => G.degree x = 1)
    ∃ r ∈ L, (∀ a ∈ L, cost a ≤ cost r) ∧
      G.IsStrongResolvingSet ((L.erase r : Finset V) : Set V) ∧
      (∑ a ∈ L.erase r, cost a) + cost r = ∑ a ∈ L, cost a ∧
      ∀ W : Finset V, G.IsStrongResolvingSet (W : Set V) →
        (∑ a ∈ L.erase r, cost a) ≤ ∑ a ∈ W, cost a := by
  obtain ⟨a, _, _, deg, _⟩ := T.exists_ne_and_degree_eq_one
  obtain ⟨r, hr, hi⟩ := Finset.exists_max_image (tips G) cost ⟨a, by simp [tips, deg]⟩
  refine ⟨r, hr, hi, (fit G T _).mpr ⟨r, hr, fun _ h => h⟩, Finset.sum_erase_add _ _ hr, ?_⟩
  intro W ok; obtain ⟨s, hs, sub⟩ := (fit G T W).mp ok
  have lo := Finset.sum_le_sum_of_subset_of_nonneg sub (f := cost) (by simp)
  have h₁ := Finset.sum_erase_add _ cost hr; have h₂ := Finset.sum_erase_add _ cost hs
  have mx := hi s hs; change (∑ a ∈ (tips G).erase r, cost a) ≤ _; omega

end Bases

end SimpleGraph
