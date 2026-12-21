/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.ResolvingSetLocallyFinite
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Finset.Max

/-!
# Strong metric generators and vertex covers

Keep the full vertex carrier in the resolving graph. Vertices outside the boundary are
isolated there; a cover cannot rely on them to meet an edge. The distance statements are for
connected graphs, where Mathlib's natural-valued `dist` is the shortest-path distance.
-/
namespace SimpleGraph.StrongMetric
open Finset
variable {V : Type*} (G : SimpleGraph V)

/-- **Strong resolution of a pair.** On a connected graph a landmark sees one endpoint on a
shortest route to the other (`geodesic_iff`). The formula uses natural-valued distances: on a
disconnected graph the zero default for an unreachable pair need not describe any route.

Source: Kuziak, Puertas, Rodríguez-Velázquez and Yero, [*Strong resolving graphs: the realization and the characterization problems*, §1.2, pp. 3–4](https://arxiv.org/pdf/1612.02843v1#page=3). -/
@[expose] public def Resolves (w x y : V) : Prop :=
  G.dist w y = G.dist w x + G.dist x y ∨ G.dist w x = G.dist w y + G.dist y x

/-- **Strong metric generator.** Every distinct vertex pair is strongly resolved by at least
one landmark in the given set. Pairs involving a landmark need no extra witness.

Source: Kuziak et al., [§1.2, pp. 3–4](https://arxiv.org/pdf/1612.02843v1#page=4). -/
@[expose] public def Generator (S : Set V) : Prop :=
  ∀ x y, x ≠ y → ∃ w ∈ S, Resolves G w x y

/-- **Maximally distant vertex.** No neighbor of `x` is farther from `y` than `x` is.
This condition is local and directional; it need not be symmetric.

Source: Kuziak et al., [§1.3, p. 4](https://arxiv.org/pdf/1612.02843v1#page=4). -/
@[expose] public def MaximalFrom (x y : V) : Prop :=
  ∀ z, G.Adj x z → G.dist z y ≤ G.dist x y

/-- **Strong resolving graph on the full vertex set.** Distinct vertices are joined exactly
when each is maximally distant from the other. The full-carrier convention retains isolates.

Source: Kuziak et al., [§1.3, pp. 5–6, full-carrier variant](https://arxiv.org/pdf/1612.02843v1#page=5), crediting Oellermann and Peters-Fransen. -/
@[expose] public def resolvingGraph : SimpleGraph V where
  Adj x y := x ≠ y ∧ MaximalFrom G x y ∧ MaximalFrom G y x
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma ds (u v : V) : G.dist u v = G.dist v u := G.dist_comm

private lemma tri (h : G.Connected) (x y z : V) : G.dist x z ≤ G.dist x y + G.dist y z :=
  h.dist_triangle

private lemma closer (h : G.Connected) {x w : V} (ne : x ≠ w) :
    ∃ z, G.Adj x z ∧ G.dist x w = 1 + G.dist z w := by
  obtain ⟨p, len⟩ := h.exists_walk_length_eq_dist x w
  cases p with
  | nil => exact (ne rfl).elim
  | @cons x z w edge p =>
    have upper := G.dist_le p; have lower := tri G h x z w
    rw [dist_eq_one_iff_adj.mpr edge] at lower; rw [Walk.length_cons] at len
    exact ⟨z, edge, by omega⟩

private lemma endpoint (h : G.Connected) {w x y} (maxi : MaximalFrom G x y)
    (sum : G.dist w y = G.dist w x + G.dist x y) : w = x := by
  by_contra ne; obtain ⟨z, edge, dec⟩ := closer G h (Ne.symm ne)
  have upper := maxi z edge; have t := tri G h w z y
  rw [ds G x w, ds G z w] at dec; omega

/-- **Only endpoints resolve an edge of the resolving graph.** A shortest route witnessing
resolution from any other vertex would extend past one endpoint to a neighbor farther away.

Source: Kuziak et al., [§1.3, Remark 3, p. 5](https://arxiv.org/pdf/1612.02843v1#page=5), for the endpoint obstruction. -/
public theorem only_endpoints (h : G.Connected) {w x y : V} (edge : (resolvingGraph G).Adj x y) :
    Resolves G w x y ↔ w = x ∨ w = y := by
  constructor
  · rintro (eq | eq)
    · exact Or.inl (endpoint G h edge.2.1 eq)
    · exact Or.inr (endpoint G h edge.2.2 eq)
  · rintro (rfl | rfl) <;> simp [Resolves]

private abbrev Extends (x y a b : V) : Prop :=
  G.dist a b = G.dist a x + G.dist x y + G.dist y b

private lemma flip {x y a b : V} (e : Extends G x y a b) : Extends G y x b a := by
  unfold Extends at *; rw [ds G b a, ds G b y, ds G y x, ds G x a]; omega

private lemma first_max (h : G.Connected) {x y a b : V} (e : Extends G x y a b)
    (best : ∀ u v, Extends G x y u v → G.dist u v ≤ G.dist a b) : MaximalFrom G a b := by
  intro z adj; by_contra! gt
  have t := tri G h z a x; rw [dist_eq_one_iff_adj.mpr adj.symm] at t
  have t' := tri G h z x b; have t'' := tri G h x y b
  have extension : Extends G x y z b := by unfold Extends at *; omega
  exact gt.not_ge (best z b extension)

/-- **Every pair extends to mutually maximal endpoints.** For distinct `x,y` there is an
edge `a,b` of the resolving graph with a shortest route in the order `a,x,y,b`. The sum of
the three segment lengths equals the whole distance; in particular either endpoint strongly
resolves the original pair.

Source: Kuziak et al., [§1.3, Remark 2 and Theorem 5, pp. 5–6](https://arxiv.org/pdf/1612.02843v1#page=5); this finite two-ended extension is derived here. -/
public theorem maximal_extension [Finite V] (h : G.Connected) {x y : V} (ne : x ≠ y) :
    ∃ a b, (resolvingGraph G).Adj a b ∧
      G.dist a b = G.dist a x + G.dist x y + G.dist y b := by
  classical
  let _ := Fintype.ofFinite V
  let s := univ.filter (fun p : V × V => Extends G x y p.1 p.2)
  have seed : (x, y) ∈ s := mem_filter.mpr ⟨mem_univ _, by simp [Extends]⟩
  obtain ⟨⟨a, b⟩, m, mx⟩ := exists_max_image s (fun p => G.dist p.1 p.2) ⟨_, seed⟩
  have e : Extends G x y a b := (mem_filter.mp m).2
  have max' (u v) (ex : Extends G x y u v) := mx (u, v) (mem_filter.mpr ⟨mem_univ _, ex⟩)
  have ab : a ≠ b := by
    intro eq; subst b; have pos := h.pos_dist_of_ne ne
    unfold Extends at e; rw [dist_self] at e; omega
  refine ⟨a, b, ⟨ab, first_max G h e max', first_max G h (flip G e) ?_⟩, e⟩
  intro u v rev; simpa only [ds G v u, ds G a b] using max' v u (flip G rev)

private lemma reads (h : G.Connected) {x y a b : V} (e : Extends G x y a b) : Resolves G a x y := by
  left; have := tri G h a x y; have := tri G h a y b; unfold Extends at e; omega

/-- **Oellermann–Peters-Fransen vertex-cover criterion.** In a finite connected graph, a
landmark set strongly resolves every pair if and only if it is a vertex cover of the strong
resolving graph. The equivalence holds for each set, not only for minimum cardinalities.

Source: Kuziak et al., [§1.3, Theorem 5, p. 6](https://arxiv.org/pdf/1612.02843v1#page=6), citing Oellermann and Peters-Fransen; the proof here uses maximal extensions. -/
public theorem generator_iff_cover [Finite V] (h : G.Connected) (S : Set V) :
    Generator G S ↔ (resolvingGraph G).IsVertexCover S := by
  constructor
  · intro gen x y edge; obtain ⟨w, mem, res⟩ := gen x y edge.1
    rcases (only_endpoints G h edge).mp res with rfl | rfl <;> tauto
  · intro cover x y ne; obtain ⟨a, b, edge, e⟩ := maximal_extension G h ne
    rcases cover edge with m | m
    · exact ⟨a, m, reads G h e⟩
    · exact ⟨b, m, (reads G h (flip G e)).symm⟩

/-- **Strong metric dimension.** The minimum extended cardinality of a set of strong
landmarks, defined directly by the geodesic condition rather than by a covering number.

Source: Kuziak et al., [§1.2, p. 4](https://arxiv.org/pdf/1612.02843v1#page=4). -/
public noncomputable def dimension : ℕ∞ := ⨅ (S : Set V) (_ : Generator G S), S.encard

/-- **Strong metric dimension equals a vertex cover number.** The optimization objective
agrees with Mathlib's `vertexCoverNum` on the full-carrier strong resolving graph.

Source: Kuziak et al., [§1.3, Theorem 5, p. 6](https://arxiv.org/pdf/1612.02843v1#page=6), crediting Oellermann and Peters-Fransen. -/
public theorem dimension_eq_cover [Finite V] (h : G.Connected) :
    dimension G = (resolvingGraph G).vertexCoverNum := by
  simp only [dimension, vertexCoverNum, generator_iff_cover G h]

/-- **Strong landmarks also resolve ordinary distance vectors.** The converse need not
hold: strong resolution requires the difference in the two distances to equal their entire
separation, not just to be nonzero. The conclusion is the ordinary resolving-set condition
used by `SimpleGraph.finite_neighborSet_of_resolving`.

Source: Kuziak et al., [§1.2, pp. 3–4](https://arxiv.org/pdf/1612.02843v1#page=3), for the distance equality. -/
public theorem ordinary_of_strong (h : G.Connected) {S : Set V} (gen : Generator G S) :
    ∀ x y, x ≠ y → ∃ w ∈ S, G.dist x w ≠ G.dist y w := by
  intro x y ne; obtain ⟨w, m, res⟩ := gen x y ne; refine ⟨w, m, ?_⟩
  have pos := h.pos_dist_of_ne ne
  rw [ds G x w, ds G y w]; rcases res with eq | eq
  · omega
  · rw [ds G y x] at eq; omega

/-- **Finite strong landmarks force local finiteness.** The ordinary resolving condition
implied by a finite strong generator gives finite neighbor sets even on an infinite connected
graph. No finiteness of the ambient vertex type is required here.

Source: `SimpleGraph.finite_neighborSet_of_resolving`, applied to strong resolution as in Kuziak et al., [§1.2, p. 3](https://arxiv.org/pdf/1612.02843v1#page=3). -/
public theorem finite_neighbors (h : G.Connected) (S : Finset V) (gen : Generator G S) (x : V) :
    (G.neighborSet x).Finite := G.finite_neighborSet_of_resolving h S (ordinary_of_strong G h gen) x


private lemma between_path (h : G.Connected) {w x y : V} :
    G.dist w y = G.dist w x + G.dist x y ↔
      ∃ p : G.Walk w y, p.IsPath ∧ p.length = G.dist w y ∧ x ∈ p.support := by
  constructor
  · intro eq; obtain ⟨a, ha⟩ := h.exists_walk_length_eq_dist w x
    obtain ⟨b, hb⟩ := h.exists_walk_length_eq_dist x y
    have len : (a.append b).length = G.dist w y := by rw [Walk.length_append, ha, hb, eq]
    refine ⟨a.append b, (a.append b).isPath_of_length_eq_dist len, len, ?_⟩
    exact (Walk.mem_support_iff_exists_append).mpr ⟨a, b, rfl⟩
  · rintro ⟨p, _, len, mem⟩; obtain ⟨a, b, rfl⟩ := Walk.mem_support_iff_exists_append.mp mem
    have := G.dist_le a; have := G.dist_le b; have := tri G h w x y; rw [Walk.length_append] at len
    omega

/-- **Geodesic interpretation of strong resolution.** A landmark strongly resolves a pair
exactly when there is an actual shortest simple path from it to one endpoint that passes
through the other. No uniqueness of a shortest path is assumed.

Source: Kuziak et al., [§1.2, p. 3](https://arxiv.org/pdf/1612.02843v1#page=3). -/
public theorem geodesic_iff (h : G.Connected) (w x y : V) : Resolves G w x y ↔
    (∃ p : G.Walk w y, p.IsPath ∧ p.length = G.dist w y ∧ x ∈ p.support) ∨
    (∃ p : G.Walk w x, p.IsPath ∧ p.length = G.dist w x ∧ y ∈ p.support) := by
  exact or_congr (between_path G h) (between_path G h)

private lemma tree_dist (t : G.IsTree) {x y : V} {p : G.Walk x y} (path : p.IsPath) :
    p.length = G.dist x y := by
  obtain ⟨q, hq, len⟩ := t.connected.exists_path_of_dist x y
  exact ((t.existsUnique_path x y).unique path hq) ▸ len

/-- **Maximal-distance vertices in a tree.** Relative to any other vertex, a vertex is
maximally distant exactly when it has a unique neighbor. An internal vertex can extend the
unique path in a direction away from the target.

Source: Kuziak et al., [§1.3, pp. 5–6, Observation 4(a)](https://arxiv.org/pdf/1612.02843v1#page=6), for the boundary and resolving graph of a tree. -/
public theorem tree_maximal (t : G.IsTree) {x y : V} (ne : x ≠ y) :
    MaximalFrom G x y ↔ ∃! z, G.Adj x z := by
  constructor
  · intro maxi; obtain ⟨p, path, len⟩ := t.connected.exists_path_of_dist x y
    refine ⟨p.snd, p.adj_snd (Walk.not_nil_of_ne ne), fun z edge => ?_⟩
    apply t.isAcyclic.eq_snd_of_adj_start path edge; by_contra out
    have l := tree_dist G t ((Walk.cons_isPath_iff edge.symm p).mpr ⟨path, out⟩)
    rw [Walk.length_cons, len] at l; have := maxi z edge; omega
  · rintro one z edge; obtain ⟨u, adj, eq⟩ := closer G t.connected ne
    rw [one.unique edge adj]; omega

/-- **The tree resolving graph is a clique on the leaves.** On the original vertex type,
all degree-one vertices form a clique and every other vertex is isolated. This is an
edge-by-edge characterization, including the two-vertex tree.

Source: Kuziak et al., [§1.3, Observation 4(a), p. 6](https://arxiv.org/pdf/1612.02843v1#page=6). -/
public theorem tree_edges [G.LocallyFinite] (t : G.IsTree) (x y : V) :
    (resolvingGraph G).Adj x y ↔ x ≠ y ∧ G.degree x = 1 ∧ G.degree y = 1 := by
  change (_ ∧ _ ∧ _) ↔ _; apply and_congr_right; intro ne
  simp only [tree_maximal G t ne, tree_maximal G t ne.symm, degree_eq_one_iff_existsUnique_adj]

/-- **Strong generators of a tree omit at most one leaf.** Internal vertices may be added
but do not replace a second omitted leaf. This describes all generators, not just minimum ones.

Source: Kuziak et al., [Observation 4(a) and Theorem 5, p. 6](https://arxiv.org/pdf/1612.02843v1#page=6), by the leaf-clique vertex-cover condition. -/
public theorem tree_generators [Finite V] [G.LocallyFinite] (t : G.IsTree) (S : Set V) :
    Generator G S ↔ ({x | G.degree x = 1} \ S : Set V).Subsingleton := by
  rw [generator_iff_cover G t.connected]; constructor
  · intro c x hx y hy; by_contra ne
    exact (c ((tree_edges G t x y).mpr ⟨ne, hx.1, hy.1⟩)).elim hx.2 hy.2
  · intro one x y edge; obtain ⟨ne, lx, ly⟩ := (tree_edges G t x y).mp edge
    by_contra! out; exact ne (one ⟨lx, out.1⟩ ⟨ly, out.2⟩)

/-- **Tree strong metric dimension.** The strong metric dimension of a finite nontrivial
tree is its number of leaves minus one. The leaves are counted as vertices of degree one in
the original graph.

Source: Kuziak et al., [§1.2, Observation 1(d), p. 4](https://arxiv.org/pdf/1612.02843v1#page=4). -/
public theorem tree_dimension [Finite V] [Nontrivial V] [G.LocallyFinite] (t : G.IsTree) :
    dimension G = ↑(Nat.card {x : V // G.degree x = 1} - 1) := by
  classical
  let _ := Fintype.ofFinite V
  let L := univ.filter (fun x : V => G.degree x = 1)
  have card : Nat.card {x : V // G.degree x = 1} = L.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have leaf : L.Nonempty := by
    obtain ⟨x, _, _, lx, _⟩ := t.exists_ne_and_degree_eq_one
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, lx⟩⟩
  obtain ⟨z, lz⟩ := leaf
  have gen : Generator G (L.erase z) := (tree_generators G t _).mpr (by
    intro x hx y hy
    have aux {v} (h : v ∈ ({i | G.degree i = 1} \ ↑(L.erase z) : Set V)) : v = z := by
      by_contra ne; exact h.2 (mem_erase.mpr ⟨ne, mem_filter.mpr ⟨mem_univ _, h.1⟩⟩)
    exact (aux hx).trans (aux hy).symm)
  rw [dimension_eq_cover G t.connected, card]; apply le_antisymm
  · have upper := ((generator_iff_cover G t.connected _).mp gen).vertexCoverNum_le
    rw [Set.encard_coe_eq_coe_finsetCard, card_erase_of_mem lz] at upper; exact upper
  · obtain ⟨S, size, cov⟩ := vertexCoverNum_exists (resolvingGraph G)
    have sub := (tree_generators G t S).mp ((generator_iff_cover G t.connected S).mpr cov)
    have tiny : (L \ S.toFinset).card ≤ 1 := Finset.card_le_one.mpr (by
      intro x hx y hy; apply sub
      · exact ⟨(mem_filter.mp (mem_sdiff.mp hx).1).2, by simpa using (mem_sdiff.mp hx).2⟩
      · exact ⟨(mem_filter.mp (mem_sdiff.mp hy).1).2, by simpa using (mem_sdiff.mp hy).2⟩)
    have split := card_le_card_sdiff_add_card (s := L) (t := S.toFinset)
    have val : S.encard = (S.toFinset.card : ℕ∞) := by
      simpa using Set.encard_coe_eq_coe_finsetCard S.toFinset
    rw [← size, val]
    exact_mod_cast (show L.card - 1 ≤ S.toFinset.card by omega)


private abbrev hood (x : V) : Set V := insert x (G.neighborSet x)

private lemma near (h : G.Connected) (x y : V) : G.dist y x ≤ 1 ↔ y ∈ hood G x := by
  change _ ↔ y = x ∨ G.Adj x y
  constructor
  · intro le; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp le with z | o
    · exact Or.inl (h.dist_eq_zero_iff.mp z)
    · exact Or.inr (dist_eq_one_iff_adj.mp o).symm
  · rintro (rfl | xy)
    · simp
    · exact (dist_eq_one_iff_adj.mpr xy.symm).le

private lemma at_one (h : G.Connected) {x y : V} (xy : G.Adj x y) :
    MaximalFrom G x y ↔ hood G x ⊆ hood G y := by
  constructor
  · intro max z hz; rcases hz with eq | hz
    · exact Or.inr (eq ▸ xy.symm)
    · exact (near G h y z).mp ((max z hz).trans_eq (dist_eq_one_iff_adj.mpr xy))
  · intro sub z e; rw [dist_eq_one_iff_adj.mpr xy]; exact (near G h y z).mpr (sub (Or.inr e))

/-- **Adjacent mutually maximal vertices are true twins.** An original edge survives in the
strong resolving graph exactly when its endpoints have equal closed neighborhoods.

Source: Kuziak et al., [§2, proof of Proposition 14, p. 8](https://arxiv.org/pdf/1612.02843v1#page=8); the adjacent-pair argument needs no diameter assumption. -/
public theorem adjacent_twins (h : G.Connected) {x y : V} (xy : G.Adj x y) :
    (resolvingGraph G).Adj x y ↔ insert x (G.neighborSet x) = insert y (G.neighborSet y) := by
  change (x ≠ y ∧ MaximalFrom G x y ∧ MaximalFrom G y x) ↔ _
  rw [at_one G h xy, at_one G h xy.symm, and_iff_right xy.ne, Set.Subset.antisymm_iff]

/-- **Diameter-two resolving graph.** When all distances are at most two, different vertices
are mutually maximal exactly if they are nonadjacent or are true twins. The statement uses
the full resolving graph so there is no need to delete isolated vertices on either side.

Source: Kuziak et al., [Proposition 14, p. 8](https://arxiv.org/pdf/1612.02843v1#page=8), adapted to the full-carrier convention. -/
public theorem diameter_two (h : G.Connected) (small : ∀ x y, G.dist x y ≤ 2) (x y : V) :
    (resolvingGraph G).Adj x y ↔ x ≠ y ∧
      (¬G.Adj x y ∨ insert x (G.neighborSet x) = insert y (G.neighborSet y)) := by
  by_cases e : G.Adj x y
  · simp [adjacent_twins G h e, e, e.ne]
  · refine ⟨fun edge => ⟨edge.1, Or.inl e⟩, ?_⟩; rintro ⟨ne, _⟩
    have d := h.one_lt_dist_of_ne_of_not_adj ne e
    exact ⟨ne, fun z _ => (small z y).trans (by omega), fun z _ =>
      (small z x).trans (by rw [ds G y x]; omega)⟩

/-- **Complement of a strong generator in diameter two.** The omitted vertices may form any
clique containing no pair of true twins, and no other set can be omitted. This distinguishes
an ordinary maximum clique from the allowable twin-free cliques.

Source: Kuziak et al., [§1.1, p. 3 and Proposition 14, p. 8](https://arxiv.org/pdf/1612.02843v1#page=8), for twin-free cliques and the diameter-two resolving graph. -/
public theorem diameter_two_generators [Finite V] (h : G.Connected)
    (small : ∀ x y, G.dist x y ≤ 2) (S : Set V) : Generator G S ↔
      ∀ x ∉ S, ∀ y ∉ S, x ≠ y → G.Adj x y ∧
        insert x (G.neighborSet x) ≠ insert y (G.neighborSet y) := by
  rw [generator_iff_cover G h]; constructor
  · intro cv x xs y ys ne; by_contra! bad
    have no : ¬G.Adj x y ∨ hood G x = hood G y := by by_cases a : G.Adj x y <;> tauto
    exact (cv ((diameter_two G h small x y).mpr ⟨ne, no⟩)).elim xs ys
  · intro keep x y edge; by_contra! out
    obtain ⟨ne, bad⟩ := (diameter_two G h small x y).mp edge
    exact bad.elim (fun no => no (keep x out.1 y out.2 ne).1) (keep x out.1 y out.2 ne).2

/-- **Bounded walk reachability.** Test for a walk of at most the given length. Keeping the
zero-step case at every depth avoids the parity restriction of exact-length reachability.

Source: Kuziak et al., [§1.1, p. 3](https://arxiv.org/pdf/1612.02843v1#page=3), for graph distance; the finite recurrence is derived here. -/
@[expose] public def within [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : ℕ → V → V → Bool
  | 0, x, y => decide (x = y)
  | k + 1, x, y => decide (x = y ∨ ∃ z, G.Adj x z ∧ within k z y = true)

private lemma within_spec [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (k : ℕ) (x y : V) :
    within G k x y = true ↔ ∃ p : G.Walk x y, p.length ≤ k := by
  induction k generalizing x with
  | zero =>
    simp only [within, decide_eq_true_eq, Nat.le_zero]; exact Walk.exists_length_eq_zero_iff.symm
  | succ k ih =>
    rw [within, decide_eq_true_eq]; constructor
    · rintro (rfl | ⟨z, e, ok⟩)
      · exact ⟨.nil, Nat.zero_le _⟩
      · obtain ⟨p, len⟩ := (ih z).mp ok; exact ⟨p.cons e, by simpa using len⟩
    · rintro ⟨p, len⟩; cases p with
      | nil => exact Or.inl rfl
      | cons e p => exact Or.inr ⟨_, e, (ih _).mpr ⟨p, by simpa using len⟩⟩

/-- **Finite shortest-distance evaluator.** Find the first attainable walk budget below the
vertex count, returning zero when there is none. This agrees with Mathlib's `dist`, including
its zero default off a connected component; the dimension theorems require connectivity.

Source: Kuziak et al., [§1.1, p. 3](https://arxiv.org/pdf/1612.02843v1#page=3), for shortest-path distance; the evaluator is derived here. -/
@[expose] public def distance [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (x y : V) : ℕ :=
  let L := (range (Fintype.card V)).filter (fun k => within G k x y)
  if ne : L.Nonempty then L.min' ne else 0

/-- **Correctness of finite distance evaluation.** The bounded walk search computes the
actual graph distance rather than an arbitrary path-length upper bound.

Source: Kuziak et al., [§1.1, p. 3](https://arxiv.org/pdf/1612.02843v1#page=3); this implements the distance used in strong resolution. -/
public theorem distance_spec [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (x y : V) :
    distance G x y = G.dist x y := by
  let L := (range (Fintype.card V)).filter (fun k => within G k x y)
  by_cases reach : G.Reachable x y
  · obtain ⟨p, path, len⟩ := reach.exists_path_of_dist
    have mem : G.dist x y ∈ L := mem_filter.mpr ⟨mem_range.mpr (len ▸ path.length_lt),
      (within_spec ..).mpr ⟨p, len.le⟩⟩
    have ne : L.Nonempty := ⟨_, mem⟩; have eq : distance G x y = L.min' ne := dite_eq_left ne
    rw [eq]; apply le_antisymm (min'_le _ _ mem)
    obtain ⟨q, le⟩ := (within_spec ..).mp (mem_filter.mp (L.min'_mem ne)).2
    exact (G.dist_le q).trans le
  · have empty : ¬L.Nonempty := by
      rintro ⟨k, m⟩; obtain ⟨p, _⟩ := (within_spec ..).mp (mem_filter.mp m).2; exact reach ⟨p⟩
    rw [G.dist_eq_zero_of_not_reachable reach]; exact dite_eq_right empty

/-- **Testing a strong landmark set.** Check the defining distance equalities on all
ordered pairs. This test is an independent finite formulation of the geodesic condition.

Source: Kuziak et al., [§1.2, p. 3](https://arxiv.org/pdf/1612.02843v1#page=3). -/
@[expose] public def check [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) : Bool :=
  let d := distance G
  decide (∀ x y, x ≠ y → ∃ w ∈ S, d w y = d w x + d x y ∨ d w x = d w y + d y x)

/-- **Correctness of the finite strong-resolution test.** Acceptance is exactly strong
resolution, and hence for a finite connected input also exactly the vertex-cover condition.

Source: Kuziak et al., [§§1.2–1.3, pp. 3–6](https://arxiv.org/pdf/1612.02843v1#page=6). -/
public theorem check_spec [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) :
    check G S = true ↔ Generator G S := by simp [check, distance_spec, Generator, Resolves]

/-- **Executable strong metric dimension.** Minimize over the accepted landmark subsets,
using the full vertex set as a feasible fallback. Enumeration is for small graphs, not an
efficient optimization claim.

Source: Kuziak et al., [§1.2, p. 4](https://arxiv.org/pdf/1612.02843v1#page=4), for the minimum strong generator. -/
@[expose] public def dimEval [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : ℕ :=
  let sizes := ((univ : Finset V).powerset.filter (fun S => check G S)).image Finset.card
  (insert (Fintype.card V) sizes).min' (insert_nonempty ..)

/-- **Correctness of the strong dimension evaluator.** The natural returned by enumeration
agrees with the extended-cardinal dimension on finite connected graphs.

Source: Kuziak et al., [§1.3, Theorem 5, p. 6](https://arxiv.org/pdf/1612.02843v1#page=6); correctness is derived here. -/
public theorem dimEval_spec [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (h : G.Connected) :
    (dimEval G : ℕ∞) = dimension G := by
  let sizes := ((univ : Finset V).powerset.filter (fun S => check G S)).image Finset.card
  let all := insert (Fintype.card V) sizes
  have good {S : Finset V} (gen : Generator G S) : S.card ∈ all := mem_insert_of_mem
    (mem_image.mpr ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      (check_spec ..).mpr gen⟩, rfl⟩)
  rw [dimension_eq_cover G h]; apply le_antisymm
  · classical
    obtain ⟨S, sz, cv⟩ := vertexCoverNum_exists (resolvingGraph G)
    have gen : Generator G S.toFinset := by simpa using (generator_iff_cover G h S).mpr cv
    have le := min'_le all _ (good gen)
    rw [← sz, ← Set.coe_toFinset S, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast le
  · have mem : dimEval G ∈ all := min'_mem ..
    rcases mem_insert.mp mem with eq | m
    · rw [eq]; exact (resolvingGraph G).isVertexCover_univ.vertexCoverNum_le.trans_eq
        (by simp)
    · obtain ⟨S, sm, eq⟩ := mem_image.mp m
      have cv := (generator_iff_cover G h _).mp ((check_spec ..).mp (mem_filter.mp sm).2)
      rw [← eq]; simpa using cv.vertexCoverNum_le


/-- **Local certificate for a shortest-distance table.** Each target column vanishes on
its diagonal, increases by at most one across an edge, and at every other vertex has a
neighbor exactly one unit closer. Symmetry and the triangle inequality need not be supplied.

Source: Kuziak et al., [§1.1, p. 3](https://arxiv.org/pdf/1612.02843v1#page=3), for the metric; this local distance certificate is derived here. -/
@[expose] public def tableCheck [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (d : V → V → ℕ) : Bool := decide ((∀ y, d y y = 0) ∧
      (∀ x z y, G.Adj x z → d x y ≤ 1 + d z y) ∧
      ∀ x y, x ≠ y → ∃ z, G.Adj x z ∧ d x y = 1 + d z y)

private lemma realize (d : V → V → ℕ) (zero : ∀ y, d y y = 0)
    (desc : ∀ x y, x ≠ y → ∃ z, G.Adj x z ∧ d x y = 1 + d z y) (x y : V) :
    ∃ w : G.Walk x y, w.length = d x y := by
  by_cases eq : x = y
  · subst y; exact ⟨.nil, (zero x).symm⟩
  · obtain ⟨z, e, dec⟩ := desc x y eq
    obtain ⟨w, len⟩ := realize d zero desc z y
    exact ⟨w.cons e, by rw [Walk.length_cons, len, dec]; omega⟩
termination_by d x y

/-- **Exactness of certified distance tables.** On a nonempty graph the local table passes
if and only if the graph is connected and the table agrees everywhere with Mathlib distance.
Following descending neighbors realizes the stated length; the edge inequalities prohibit
any shorter route.

Source: Kuziak et al., [§1.1, p. 3](https://arxiv.org/pdf/1612.02843v1#page=3), for the finite connected metric; certificate correctness is derived here. -/
public theorem tableCheck_spec [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Nonempty V]
    (d : V → V → ℕ) : tableCheck G d = true ↔ G.Connected ∧ ∀ x y, d x y = G.dist x y := by
  rw [tableCheck, decide_eq_true_eq]; constructor
  · rintro ⟨zero, lip, desc⟩
    have conn : G.Connected := ⟨fun x y => ⟨(realize G d zero desc x y).choose⟩⟩
    refine ⟨conn, ?_⟩; intro x y
    have lower {u v} (w : G.Walk u v) : d u y ≤ w.length + d v y := by
      induction w with
      | nil => simp
      | cons e _ ih => have := lip _ _ y e; simp only [Walk.length_cons]; omega
    obtain ⟨w, len⟩ := realize G d zero desc x y
    obtain ⟨p, l⟩ := conn.exists_walk_length_eq_dist x y
    exact le_antisymm (by simpa [l, zero] using lower p) (len ▸ G.dist_le w)
  · rintro ⟨conn, eq⟩; simp only [eq]
    refine ⟨fun _ => G.dist_self, ?_, fun _ _ ne => closer G conn ne⟩
    intro x z y e; exact (dist_eq_one_iff_adj.mpr e) ▸ tri G conn x z y

/-- **Checking a cover against a supplied distance table.** For each distinct pair omitted
by the landmarks, require that at least one endpoint has a neighbor farther from the other.
This tests the edge-covering condition without enumerating geodesics.

Source: Kuziak et al., [§1.3, Theorem 5, p. 6](https://arxiv.org/pdf/1612.02843v1#page=6), for the full-carrier vertex-cover reduction. -/
@[expose] public def coverCheck [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (d : V → V → ℕ) (S : Finset V) : Bool := decide (∀ x y, x ≠ y →
      (∀ z, G.Adj x z → d z y ≤ d x y) → (∀ z, G.Adj y z → d z x ≤ d y x) → x ∈ S ∨ y ∈ S)

/-- **Strong landmark verification from certified distances.** Once the input distance
table passes its local check, the finite cover verifier is sound and complete for the original
strong metric generator predicate, with no prior assumption of connectivity.

Source: Kuziak et al., [§1.3, Theorem 5, p. 6](https://arxiv.org/pdf/1612.02843v1#page=6); this combines the reduction with the local table certificate. -/
public theorem coverCheck_spec [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Nonempty V]
    {d : V → V → ℕ} (cert : tableCheck G d = true) (S : Finset V) :
    coverCheck G d S = true ↔ Generator G S := by
  obtain ⟨conn, eq⟩ := (tableCheck_spec G d).mp cert
  rw [coverCheck, decide_eq_true_eq, generator_iff_cover G conn]; simp only [eq]
  exact ⟨fun h _ _ e => h _ _ e.1 e.2.1 e.2.2, fun h _ _ ne a b => h ⟨ne, a, b⟩⟩


/-- **Twin-free clique.** A clique containing no distinct pair with the same closed
neighborhood in the ambient graph. The closed neighborhoods are not restricted to the clique.

Source: Kuziak et al., [§1.1, p. 3](https://arxiv.org/pdf/1612.02843v1#page=3), definition of a twin-free clique. -/
@[expose] public def TwinFreeClique (S : Finset V) : Prop := G.IsClique (S : Set V) ∧
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → insert x (G.neighborSet x) ≠ insert y (G.neighborSet y)

/-- **Maximum size of a twin-free clique.** The empty clique is permitted. Vertices which
are true twins cannot be counted twice, even if they belong to a common maximum clique.

Source: Kuziak et al., [§1.1, p. 3](https://arxiv.org/pdf/1612.02843v1#page=3), for the twin-free clique number. -/
public noncomputable def twinFreeNumber [Fintype V] : ℕ := by
  classical exact ((univ : Finset V).powerset.filter (TwinFreeClique G)).sup Finset.card

/-- **Strong dimension plus the twin-free clique number.** On a finite connected graph with
all distances at most two these two numbers sum to the order. This counts original vertices,
including any isolated vertices of the resolving graph.

Source: Kuziak et al., [§1.1, p. 3 and Proposition 14, p. 8](https://arxiv.org/pdf/1612.02843v1#page=8); this optimization identity follows by taking complements of landmark sets. -/
public theorem diameter_two_dimension [Fintype V] (h : G.Connected)
    (small : ∀ x y, G.dist x y ≤ 2) :
    dimension G + ↑(twinFreeNumber G) = ↑(Fintype.card V) := by
  classical
  let Q := (univ : Finset V).powerset.filter (TwinFreeClique G)
  have ok (S : Finset V) : Generator G (S : Set V) ↔ TwinFreeClique G Sᶜ := by
    rw [diameter_two_generators G h small]; unfold TwinFreeClique IsClique Set.Pairwise
    simp only [Finset.mem_coe, Finset.mem_compl]; constructor
    · intro all; exact ⟨fun x hx y hy ne => (all x hx y hy ne).1,
        fun x hx y hy ne => (all x hx y hy ne).2⟩
    · rintro ⟨cl, nt⟩ x hx y hy ne; exact ⟨cl hx hy ne, nt x hx y hy ne⟩
  have feasible : Q.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by
    simp [TwinFreeClique]⟩⟩
  obtain ⟨C,cm,sz⟩ := exists_mem_eq_sup Q feasible Finset.card
  change twinFreeNumber G = C.card at sz
  have cover := (generator_iff_cover G h _).mp ((ok Cᶜ).mpr (by simpa using (mem_filter.mp cm).2))
  rw [dimension_eq_cover G h, sz]; apply le_antisymm
  · have le := cover.vertexCoverNum_le; rw [Set.encard_coe_eq_coe_finsetCard] at le
    calc
      _ ≤ (Cᶜ.card : ℕ∞) + C.card := add_le_add_left le _
      _ = _ := by exact_mod_cast card_compl_add_card C
  · obtain ⟨S, size, cv⟩ := vertexCoverNum_exists (resolvingGraph G)
    have g : Generator G S.toFinset := by simpa using (generator_iff_cover G h S).mpr cv
    have mem : S.toFinsetᶜ ∈ Q := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), (ok _).mp g⟩
    have le : S.toFinsetᶜ.card ≤ C.card := sz ▸ Finset.le_sup (f := Finset.card) mem
    have co : S.encard = (S.toFinset.card : ℕ∞) := by
      simpa using Set.encard_coe_eq_coe_finsetCard S.toFinset
    rw [← size, co]; exact_mod_cast (show Fintype.card V ≤ S.toFinset.card + C.card by
      have := card_compl_add_card S.toFinset; omega)

end SimpleGraph.StrongMetric
