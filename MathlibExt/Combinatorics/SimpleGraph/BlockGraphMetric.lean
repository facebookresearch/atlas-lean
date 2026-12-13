/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.TreeMetric
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum

/-!
# Block graphs and zero hyperbolicity of the vertex metric

A block here is a maximal connected induced piece not disconnected by deleting any one
vertex. Bridges qualify as two-vertex pieces. Distances are measured only on vertices,
not on the continuous interiors of edges. The canonical tree has the graph vertices on one
side and their maximal cliques on the other, with length one half on each incidence.
-/
namespace SimpleGraph.BlockMetric
open Set
open MathlibExt.Biology.Phylogenetics.Buneman
variable {V W : Type*}

/-- **Zero hyperbolicity on graph vertices.** The sum for any pairing of four vertices is
at most the maximum of the sums for the other two pairings. Permuting the vertices says
that the largest two sums agree. The graph characterization assumes connectedness.

Source: Y. Wu and C. Zhang, [*Chordality and hyperbolicity of a graph*, pp. 1, 3–4](https://arxiv.org/pdf/0910.3544v3#page=4), vertex-distance four-point condition. -/
@[expose] public def Zero (G : SimpleGraph V) := ∀ x y z t, G.dist x y + G.dist z t ≤ max
    (G.dist x z + G.dist y t) (G.dist x t + G.dist y z)

/-- **Vertex set without an internal cut vertex.** The induced piece is nonempty and
preconnected, and any two surviving vertices are still joined *inside the piece* after any
single vertex is removed. This convention also covers a bridge or an isolated singleton.

Source: Wu and Zhang, [p. 4](https://arxiv.org/pdf/0910.3544v3#page=4), blocks and 2-connected components. -/
@[expose] public def NoCut (G : SimpleGraph V) (S : Set V) := S.Nonempty ∧
    (G.induce S).Preconnected ∧ ∀ z : V, (G.induce (S \ {z})).Preconnected

/-- **Completeness of every block.** Each inclusion-maximal vertex set with no internal cut
vertex induces a complete graph. This is a condition on the original unweighted graph,
independent of its distances or any tree representation.

Source: Wu and Zhang, [p. 4](https://arxiv.org/pdf/0910.3544v3#page=4), characterization of block graphs. -/
@[expose] public def CliqueBlocks (G : SimpleGraph V) := ∀ S, Maximal (NoCut G) S → G.IsClique S

private abbrev Join (G : SimpleGraph V) (S : Set V) (u v : V) := ∃ p :
    G.Walk u v, ∀ x ∈ p.support, x ∈ S

private lemma reflJ {G : SimpleGraph V} {S : Set V} {x : V} (hx : x ∈ S) : Join G S x x :=
    ⟨.nil, by simpa using hx⟩

private lemma edgeJ {G : SimpleGraph V} {S : Set V} {x y : V} (xy : G.Adj x y) (hx : x ∈ S) (hy :
    y ∈ S) : Join G S x y := ⟨xy.toWalk, by simpa [Adj.toWalk] using And.intro hx hy⟩

private lemma symmJ {G : SimpleGraph V} {S : Set V} {x y : V} : Join G S x y → Join G S y x := by
  rintro ⟨p, h⟩; exact ⟨p.reverse, by simpa using h⟩

private lemma transJ {G : SimpleGraph V} {S : Set V} {x y z : V} :
    Join G S x y → Join G S y z → Join G S x z := by
  rintro ⟨p, h⟩ ⟨q, k⟩
  exact ⟨p.append q, fun _ m => ((Walk.mem_support_append_iff ..).mp m).elim (h _) (k _)⟩

private lemma monoJ {G : SimpleGraph V} {S T : Set V} {x y : V} (st : S ⊆ T) :
    Join G S x y → Join G T x y := by
  rintro ⟨p, h⟩; exact ⟨p, fun z m => st (h z m)⟩

private lemma inJ {G : SimpleGraph V} {S : Set V} {x y : S} :
    (G.induce S).Reachable x y ↔ Join G S x.val y.val := by
  constructor
  · rintro ⟨p⟩; induction p with
    | nil => exact reflJ (Subtype.property _)
    | cons h _ ih => exact transJ (edgeJ h (Subtype.property _) (Subtype.property _)) ih
  · rintro ⟨p, h⟩; exact (p.induce S h).reachable

private lemma via_step {G : SimpleGraph V} (conn : G.Connected) (zero : Zero G) {r p x y : V}
    (via : G.dist r x = G.dist r p + G.dist p x) (px : p ≠ x) (py : p ≠ y)
      (edge : G.Adj x y) : G.dist r y = G.dist r p + G.dist p y := by
  have h := zero r x p y
  rw [dist_eq_one_iff_adj.mpr edge, G.dist_comm (u := x) (v := p)] at h
  have t := conn.dist_triangle (u := r) (v := p) (w := y)
  have pos := conn.pos_dist_of_ne px; have pos' := conn.pos_dist_of_ne py; omega

private lemma sep {G : SimpleGraph V} (conn : G.Connected) (zero : Zero G) {r p y : V} (rp :
    r ≠ p) (via : G.dist r y = G.dist r p + G.dist p y) : ¬Join G {v | v ≠ p} y r := by
  rintro ⟨q, h⟩
  have propagate {a b : V} (w : G.Walk a b) (avoid : ∀ x ∈ w.support, x ≠ p) (start : G.dist r a =
    G.dist r p + G.dist p a) : G.dist r b = G.dist r p + G.dist p b := by
    induction w with
    | nil => exact start
    | cons e w ih =>
      exact ih (fun _ m => avoid _ (List.mem_cons_of_mem _ m)) (via_step conn zero start (Ne.symm
        (avoid _ (by simp))) (Ne.symm (avoid _ (List.mem_cons_of_mem _ w.start_mem_support))) e)
  have contra := propagate q h via
  have pos := conn.pos_dist_of_ne rp; rw [dist_self] at contra; omega

/-- **Interior geodesic vertices separate the endpoints.** If `p` is distinct from both
endpoints and lies on a shortest route from `r` to `y` in distance, then no walk from `r`
to `y` survives deletion of `p`. The graph is connected and its vertex distances satisfy
the four-point condition.

Source: Wu and Zhang, [pp. 3–4](https://arxiv.org/pdf/0910.3544v3#page=4); separator consequence of the four-point inequality derived here. -/
public theorem geodesic_separates {G : SimpleGraph V} (conn : G.Connected) (zero : Zero G)
    {r p y : V} (rp : r ≠ p) (yp : y ≠ p) (via : G.dist r y = G.dist r p + G.dist p y) :
    ¬ (G.induce {v | v ≠ p}).Reachable ⟨r, rp⟩ ⟨y, yp⟩ :=
  fun h => sep conn zero rp via (inJ.mp h.symm)

private lemma first {G : SimpleGraph V} (conn : G.Connected) {r y : V} (ne : r ≠ y) :
    ∃ p, G.Adj r p ∧ G.dist r y = 1 + G.dist p y := by
  obtain ⟨q, h⟩ := conn.exists_walk_length_eq_dist r y; cases q with
  | nil => exact (ne rfl).elim
  | @cons _ p _ edge q =>
    refine ⟨_, edge, ?_⟩
    have tri := conn.dist_triangle (u := r) (v := p) (w := y)
    have le := G.dist_le q
    simp only [Walk.length_cons] at h; have adj := dist_eq_one_iff_adj.mpr edge; omega

/-- **Zero hyperbolicity forces clique blocks.** An interior vertex on a shortest path
separates its endpoints. Indeed the four-point condition propagates equality in the triangle
inequality along any edge avoiding that vertex. Nonneighbors therefore cannot lie in one block.

Source: Wu and Zhang, [p. 4](https://arxiv.org/pdf/0910.3544v3#page=4), zero hyperbolicity implies block graph; separator argument given here. -/
public theorem cliqueBlocks_of_zero {G : SimpleGraph V} (conn : G.Connected) (zero : Zero G) :
    CliqueBlocks G := by
  intro S block r hr y hy ne
  by_contra no; obtain ⟨p, rp, len⟩ := first conn ne; have py : y ≠ p := fun eq => no (eq.symm ▸ rp)
  have path := block.1.2.2 p (⟨y, hy, py⟩ : ↥(S \ {p})) ⟨r, hr, rp.ne⟩
  apply sep conn zero (y := y) rp.ne (by rwa [dist_eq_one_iff_adj.mpr rp])
  exact monoJ (S := S \ {p}) (fun _ h => h.2) (inJ.mp path)

private lemma cover [Finite V] {P : Set V → Prop} {S : Set V} (h : P S) :
    ∃ T, S ⊆ T ∧ Maximal P T := exists_maximal_ge_of_wellFoundedGT P S h

private lemma clique_of_piece [Finite V] {G : SimpleGraph V} (blocks : CliqueBlocks G) {S :
    Set V} (hs : NoCut G S) : G.IsClique S := by
  obtain ⟨B, inc, hB⟩ := cover hs; exact (blocks B hB).subset inc

private lemma pair_clique {G : SimpleGraph V} {x y : V} (h : G.Adj x y) : G.IsClique ({x, y} :
    Set V) := isClique_pair.mpr (fun _ => h)

private lemma piece_of_clique {G : SimpleGraph V} {S : Set V} (non : S.Nonempty) (cl :
    G.IsClique S) : NoCut G S := by
  refine ⟨non, ?_, ?_⟩
  · intro a b; by_cases eq : a = b; · exact eq ▸ Reachable.rfl
    exact (show (G.induce S).Adj a b from cl a.property b.property (fun h => eq
      (Subtype.ext h))).reachable
  · intro z a b; by_cases eq : a = b; · exact eq ▸ Reachable.rfl
    exact (show (G.induce (S \ {z})).Adj a b from cl a.property.1 b.property.1 (fun h => eq
      (Subtype.ext h))).reachable

private lemma rootJoin {G : SimpleGraph V} {S : Set V} {u v : V} (p : G.Walk u v) (inc :
    ∀ x ∈ p.support, x ∈ S) {w : V} (hw : w ∈ p.support) : Join G S u w := by
  obtain ⟨a, b, eq⟩ := p.mem_support_iff_exists_append.mp hw
  subst p; exact ⟨a, fun x m => inc x ((Walk.mem_support_append_iff ..).mpr (.inl m))⟩
-- A path outside c between two neighbors, together with c, forms a no-cut piece. If a
-- path vertex is deleted, each remaining vertex can still use at least one of the two ends.

private lemma rim {G : SimpleGraph V} {c u v : V} (cu : G.Adj c u) (cv : G.Adj c v) (p :
    G.Walk u v) (path : p.IsPath) (avoid : ∀ x ∈ p.support, x ≠ c) : NoCut G (insert c
      {x | x ∈ p.support}) := by
  let S : Set V := insert c {x | x ∈ p.support}
  have inc : ∀ x ∈ p.support, x ∈ S := fun _ h => Or.inr h
  have pre {x : V} (hx : x ∈ S) : Join G S c x := by
    rcases hx with eq | m
    · subst x; exact reflJ (Or.inl rfl : c ∈ S)
    · exact transJ (edgeJ cu (Or.inl rfl) (inc _ p.start_mem_support)) (rootJoin p inc m)
  refine ⟨⟨c, Or.inl rfl⟩, fun x y => inJ.mpr (transJ (symmJ (pre x.2)) (pre y.2)), ?_⟩
  intro t x y; apply inJ.mpr; by_cases tc : t = c
  · subst t
    have go {a : V} (m : a ∈ S \ {c}) : Join G (S \ {c}) u a := rootJoin (S :=
      S \ {c}) p (fun z h => ⟨inc z h, avoid z h⟩) (m.1.resolve_left m.2)
    exact transJ (symmJ (go x.2)) (go y.2)
  · have cc : c ∈ S \ {t} := ⟨Or.inl rfl, Ne.symm tc⟩
    have go {a : V} (m : a ∈ S \ {t}) : Join G (S \ {t}) c a := by
      rcases m.1 with eq | on; · subst a; exact reflJ cc
      obtain ⟨l, r, gl⟩ := p.mem_support_iff_exists_append.mp on; have simple := gl ▸ path
      have il (z : V) (h : z ∈ l.support) : z ∈ S :=
        inc z (gl.symm ▸ (Walk.mem_support_append_iff ..).mpr (.inl h))
      have ir (z : V) (h : z ∈ r.support) : z ∈ S :=
        inc z (gl.symm ▸ (Walk.mem_support_append_iff ..).mpr (.inr h))
      by_cases tl : t ∈ l.support
      · have tr : t ∉ r.support := fun h => (simple.ne_of_mem_support_of_append
          (Ne.symm m.2) tl h) rfl
        have hr (z : V) (h : z ∈ r.support) : z ∈ S \ {t} := ⟨ir z h, fun e => tr (e ▸ h)⟩
        exact transJ (edgeJ cv cc (hr _ r.end_mem_support)) (symmJ ⟨r, hr⟩)
      · have hl (z : V) (h : z ∈ l.support) : z ∈ S \ {t} := ⟨il z h, fun e => tl (e ▸ h)⟩
        exact transJ (edgeJ cu cc (hl _ l.start_mem_support)) ⟨l, hl⟩
    exact transJ (symmJ (go x.2)) (go y.2)

private lemma gate [Finite V] {G : SimpleGraph V} (blocks : CliqueBlocks G) {c u v : V} (cu :
    G.Adj c u) (cv : G.Adj c v) (ne : u ≠ v) (other : Join G {x | x ≠ c} u v) : G.Adj u v := by
  classical
  obtain ⟨w, avoid⟩ := other
  let p := w.bypass
  have hs := rim cu cv p w.bypass_isPath (fun x h => avoid x (w.support_bypass_subset_support h))
  exact clique_of_piece blocks hs (Or.inr p.start_mem_support) (Or.inr p.end_mem_support) ne

private abbrev K (G : SimpleGraph V) := {S : Set V // Maximal G.IsClique S}

private lemma extend {G : SimpleGraph V} [Finite V] {S : Set V} (cl : G.IsClique S) : ∃ C :
    K G, S ⊆ C.val := by
  obtain ⟨T, h, t⟩ := cover cl; exact ⟨⟨T, t⟩, h⟩

private lemma glue [Finite V] {G : SimpleGraph V} (blocks : CliqueBlocks G) {A B : K G} {a b :
    V} (ne : a ≠ b) (aa : a ∈ A.val) (ab : a ∈ B.val) (ba : b ∈ A.val) (bb : b ∈ B.val) : A = B :=
      by
  have join {x y : V} (hx : x ∈ A.val) (hy : y ∈ B.val) (xy : x ≠ y) : G.Adj x y := by
    by_cases ax : x = a; · exact ax ▸ B.property.1 ab hy (ax ▸ xy)
    by_cases ay : y = a; · exact ay ▸ A.property.1 hx aa (ay ▸ xy)
    by_cases bx : x = b; · exact bx ▸ B.property.1 bb hy (bx ▸ xy)
    by_cases by' : y = b; · exact by' ▸ A.property.1 hx ba (by' ▸ xy)
    exact gate blocks (A.property.1 aa hx (Ne.symm ax)) (B.property.1 ab hy (Ne.symm ay)) xy
      (transJ (edgeJ (A.property.1 hx ba bx) ax ne.symm) (edgeJ (B.property.1 bb hy
        (Ne.symm by')) ne.symm ay))
  have cl : G.IsClique (A.val ∪ B.val) := by
    intro x hx y hy xy; rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact A.property.1 hx hy xy
    · exact join hx hy xy
    · exact (join hy hx xy.symm).symm
    · exact B.property.1 hx hy xy
  exact Subtype.ext ((subset_union_left.trans (B.property.2 cl subset_union_right)).antisymm
    (subset_union_right.trans (A.property.2 cl subset_union_left)))

/-- **Canonical vertex–clique incidence graph.** Retain every vertex and add one node for
each inclusion-maximal clique. A vertex is joined exactly to the cliques containing it.
The two kinds of nodes are disjoint, even for a singleton clique.

Source: Wu and Zhang, [p. 4](https://arxiv.org/pdf/0910.3544v3#page=4), block graph characterization; explicit half-edge realization derived here. -/
@[expose] public def incidence (G : SimpleGraph V) : SimpleGraph (V ⊕ {S :
    Set V // Maximal G.IsClique S}) where
  Adj
    | .inl x, .inr C => x ∈ C.val
    | .inr C, .inl x => x ∈ C.val
    | _, _ => False
  symm := ⟨by intro a b; cases a <;> cases b <;> exact id⟩
  loopless := ⟨by intro a; cases a <;> exact id⟩

private lemma member {G : SimpleGraph V} (non : Nonempty V) (C : K G) : C.val.Nonempty := by
  obtain ⟨v⟩ := non
  by_contra h
  have eq := not_nonempty_iff_eq_empty.mp h
  have inc := C.property.2 (isClique_singleton (G := G) v) (eq ▸ empty_subset _)
  exact h ⟨v, inc (mem_singleton _)⟩

private lemma liftWalk [Finite V] {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : ∃ w :
    (incidence G).Walk (.inl u) (.inl v), w.length = 2 * p.length := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons u v z h p ih =>
    obtain ⟨C, inc⟩ := extend (pair_clique h)
    obtain ⟨q, len⟩ := ih
    have a : (incidence G).Adj (.inl u) (.inr C) := inc (Or.inl rfl)
    have b : (incidence G).Adj (.inr C) (.inl v) := inc (Or.inr rfl)
    exact ⟨.cons a (.cons b q), by simp [len]; omega⟩

private lemma inc_conn [Finite V] {G : SimpleGraph V} (conn : G.Connected) :
    (incidence G).Connected := by
  obtain ⟨r⟩ := conn.nonempty; have root (u : V) : (incidence G).Reachable (.inl r) (.inl u) := by
    obtain ⟨p⟩ := conn r u; obtain ⟨q, _⟩ := liftWalk p; exact q.reachable
  have all (a : V ⊕ K G) : (incidence G).Reachable (.inl r) a := by
    cases a with
    | inl u => exact root u
    | inr C =>
      obtain ⟨u, hu⟩ := member conn.nonempty C
      exact (root u).trans (show (incidence G).Adj (.inl u) (.inr C) from hu).reachable
  rw [connected_iff]; exact ⟨fun u v => (all u).symm.trans (all v), ⟨.inl r⟩⟩

private lemma cldist {G : SimpleGraph V} {C : K G} {u v : V} (hu : u ∈ C.val) (hv : v ∈ C.val) :
    G.dist u v ≤ 1 := by
  by_cases e : u = v
  · subst v; simp
  · exact (dist_eq_one_iff_adj.mpr (C.property.1 hu hv e)).le

/-- **Incidence distance between original vertices.** Two incidence steps simulate one
graph edge, and every vertex–clique–vertex traversal costs two steps while moving at most
one edge in the original graph. This identity holds even when the incidence graph has cycles.

Source: Wu and Zhang, [vertex metric, pp. 1–4](https://arxiv.org/pdf/0910.3544v3#page=1); explicit distance identity derived here. -/
public theorem incidence_dist [Finite V] {G : SimpleGraph V} (conn : G.Connected) (r v : V) :
    (incidence G).dist (.inl r) (.inl v) = 2 * G.dist r v := by
  obtain ⟨p, plen⟩ := conn.exists_walk_length_eq_dist r v
  obtain ⟨q, qlen⟩ := liftWalk p
  apply le_antisymm ((incidence G).dist_le q |>.trans (qlen.trans (congrArg (2*·) plen)).le)
  let bound : V ⊕ K G → ℕ → Prop
    | .inl u, k => 2 * G.dist r u ≤ k
    | .inr C, k => ∀ u ∈ C.val, 2 * G.dist r u ≤ k + 1
  have step {a b : V ⊕ K G} (h : (incidence G).Adj a b) {k : ℕ} (ok : bound a k) : bound b
    (k + 1) := by
    cases a with
    | inl x => cases b with
      | inl y => exact h.elim
      | inr C =>
        intro y hy
        have short := cldist (C := C) h hy
        have tri := conn.dist_triangle (u := r) (v := x) (w := y)
        change 2 * G.dist r x ≤ k at ok; omega
    | inr C => cases b with
      | inl y => exact ok _ h
      | inr D => exact h.elim
  have follow {a b} (w : (incidence G).Walk a b) (k : ℕ) (ok : bound a k) : bound b
    (k + w.length) := by
    induction w generalizing k with
    | nil => exact ok
    | cons e p ih =>
      have transfer := ih (k + 1) (step e ok)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using transfer
  obtain ⟨w, len⟩ := (inc_conn conn).exists_walk_length_eq_dist (.inl r) (.inl v)
  have endp := follow w 0 (show 2 * G.dist r r ≤ 0 by simp)
  change 2 * G.dist r v ≤ 0 + w.length at endp; omega

private lemma same_side [Finite V] {G : SimpleGraph V} (blocks : CliqueBlocks G) {C D : K G}
    {x y u : V} (xc : x ∈ C.val) (xd : x ∈ D.val) (yc : y ∈ C.val) (ud : u ∈ D.val) (yx : y ≠ x)
      (ux : u ≠ x) (reach : Join G {v | v ≠ x} y u) : C = D := by
  by_cases eq : y = u; · exact glue blocks yx yc (eq.symm ▸ ud) xc xd
  have xy := C.property.1 xc yc yx.symm
  have xu := D.property.1 xd ud ux.symm; have yu := gate blocks xy xu eq reach
  have tri : G.IsClique (insert x {y, u}) := (pair_clique yu).insert
    (by intro z hz _; rcases hz with h | h <;> first | exact h ▸ xy | exact h ▸ xu)
  obtain ⟨B, inc⟩ := extend tri
  have xb := inc (Or.inl rfl)
  have yb := inc (Or.inr (Or.inl rfl))
  have ub := inc (Or.inr (Or.inr rfl))
  exact (glue blocks yx yc yb xc xb).trans (glue blocks ux ub ud xb xd)

private lemma stable_walk {W : Type*} {H : SimpleGraph W} {P : W → Prop} (step : ∀
    {a b}, H.Adj a b → (P a ↔ P b)) {u v : W} (q : H.Walk u v) : P u ↔ P v := by
  induction q with
  | nil => rfl
  | cons e _ ih => exact (step e).trans ih

private lemma incidence_bridge [Finite V] {G : SimpleGraph V} (blocks : CliqueBlocks G) {C :
    K G} {x : V} (hx : x ∈ C.val) : (incidence G).IsBridge s(.inl x, .inr C) := by
  -- Removing the incidence x–C leaves two sides. Shade the vertices reachable from C
  -- without using x; two cliques through x cannot meet that same side.
  let shade (u : V) := ∃ y ∈ C.val, y ≠ x ∧ Join G {w | w ≠ x} y u
  have away {u : V} (hu : shade u) : u ≠ x := by
    obtain ⟨_, _, _, p, h⟩ := hu; exact h _ p.end_mem_support
  let P : V ⊕ K G → Prop
    | .inl u => shade u
    | .inr L => L = C ∨ ∃ u ∈ L.val, shade u
  let H := (incidence G).deleteEdges {s(.inl x, .inr C)}
  have cross {v : V} {L : K G} (e : H.Adj (.inl v) (.inr L)) : P (.inl v) ↔ P (.inr L) := by
    obtain ⟨mem, notEdge⟩ := deleteEdges_adj.mp e
    change v ∈ L.val at mem; refine ⟨fun sh => Or.inr ⟨v, mem, sh⟩, ?_⟩
    rintro (eq | ⟨u, hu, sh⟩)
    · subst L; have vx : v ≠ x := by rintro rfl; exact notEdge rfl
      exact ⟨v, mem, vx, reflJ vx⟩
    · by_cases eq : v = x
      · subst v; obtain ⟨y, yc, yx, reach⟩ := sh; have ux : u ≠ x := by
          obtain ⟨p, h⟩ := reach; exact h _ p.end_mem_support
        have cl := same_side blocks hx mem yc hu yx ux reach; subst L; exact (notEdge rfl).elim
      · by_cases uv : u = v; · exact uv ▸ sh
        have ux := away sh
        obtain ⟨y, yc, yx, reach⟩ := sh
        exact ⟨y, yc, yx, transJ reach (edgeJ (L.property.1 hu mem uv) ux eq)⟩
  have step {a b} (h : H.Adj a b) : P a ↔ P b := by
    cases a <;> cases b <;> first | exact cross h | exact (cross h.symm).symm | exact
      (deleteEdges_adj.mp h).1.elim
  apply isBridge_iff.mpr; rintro ⟨q⟩; exact away ((stable_walk step q).mpr (Or.inl rfl)) rfl

/-- **The vertex–block incidence graph is a tree.** For a connected graph whose blocks
are cliques, every vertex–clique incidence is a bridge. After deleting an original vertex,
its neighbors belonging to different maximal cliques cannot be joined without it.

Source: Wu and Zhang, [p. 4](https://arxiv.org/pdf/0910.3544v3#page=4); canonical incidence-tree construction derived here. -/
public theorem incidence_isTree [Finite V] {G : SimpleGraph V} (conn : G.Connected) (blocks :
    CliqueBlocks G) : (incidence G).IsTree := by
  refine ⟨inc_conn conn, isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩; intro a b h
  cases a with
  | inl x => cases b with
    | inl y => exact h.elim
    | inr C => exact incidence_bridge (C := C) (x := x) blocks h
  | inr C => cases b with
    | inl x => rw [Sym2.eq_swap]; exact incidence_bridge (C := C) (x := x) blocks h
    | inr D => exact h.elim

private lemma tree_path_length {T : SimpleGraph W} (tree : T.IsTree) {a b : W} (p : T.Walk a b)
    (hp : p.IsPath) : p.length = T.dist a b := by
  obtain ⟨q, hq, len⟩ := tree.connected.exists_path_of_dist a b
  rw [(tree.existsUnique_path a b).unique hp hq, len]

/-- **Canonical realization with half-length edges.** The integer incidence-tree distance
between the nodes of any two original vertices is twice their original distance. Thus giving
every incidence edge length one half realizes the original metric, with clique nodes as
additional points. No new points are asserted to be original graph vertices.

Source: Wu and Zhang, [p. 4](https://arxiv.org/pdf/0910.3544v3#page=4), tree metrics of zero-hyperbolic graphs; explicit realization derived here. -/
public theorem half_realization [Finite V] {G : SimpleGraph V} (conn : G.Connected) (blocks :
    CliqueBlocks G) (x y : V) (p : (incidence G).Walk (.inl x) (.inl y)) (hp : p.IsPath) :
      (p.length:ℝ)/2 = (G.dist x y:ℝ) := by
  rw [tree_path_length (incidence_isTree conn blocks) p hp, incidence_dist conn]; push_cast; ring

private lemma realization [Finite V] {G : SimpleGraph V} (conn : G.Connected) (incTree :
    (incidence G).IsTree) : IsTreeMetric (fun x y => (G.dist x y:ℝ)) := by
  classical
  let H := incidence G
  let I := V ⊕ K G
  let _ := Fintype.ofFinite V
  let _ : Finite I := inferInstanceAs (Finite (V ⊕ K G))
  let _ := Fintype.ofFinite I
  let eqv := Fintype.equivFin I
  let T := H.map eqv.toEmbedding
  let f : H ≃g T := Iso.map eqv H; have tree := f.isTree_iff.mp incTree
  -- Relabel the canonical finite tree for the universe of the Buneman representation.
  refine ⟨Fin (Fintype.card I), inferInstance, T, tree, fun _ => 1/2, fun v => f (.inl v),
    fun _ _ => by norm_num, ?_⟩
  intro x y p hp; have len := tree_path_length tree p hp; rw [f.dist_eq, incidence_dist conn] at len
  simp [List.map_const', len]; ring

/-- **Block graphs are exactly zero-hyperbolic graphs.** For a finite connected unweighted
graph, the four-point condition on distances between vertices holds exactly when every
block induces a clique. The single-vertex graph and bridges are included. This concerns
the vertex metric, not hyperbolicity after edges have been filled with real intervals.

Source: Wu and Zhang, [*Chordality and hyperbolicity of a graph*, p. 4](https://arxiv.org/pdf/0910.3544v3#page=4), classical zero-hyperbolicity characterization. -/
public theorem zero_iff_cliqueBlocks [Finite V] {G : SimpleGraph V} (conn : G.Connected) :
    Zero G ↔ CliqueBlocks G := by
  refine ⟨cliqueBlocks_of_zero conn, ?_⟩
  intro blocks x y z t
  have h := (realization conn (incidence_isTree conn blocks)).fourPointCondition x y z t
  exact_mod_cast h

/-- **Graph-theoretic recognition of tree vertex metrics.** For the shortest-path distance
of a finite connected graph, allowing positive weighted tree representations with extra
vertices gives exactly block graphs. In this graph-specific case the incidence construction
suffices instead of arbitrary Steiner vertices and arbitrary positive lengths.

Source: Wu and Zhang, [p. 4](https://arxiv.org/pdf/0910.3544v3#page=4); Buneman's four-point criterion as in `TreeMetric`. -/
public theorem treeMetric_iff_cliqueBlocks [Finite V] {G : SimpleGraph V} (conn : G.Connected) :
    IsTreeMetric (fun x y => (G.dist x y:ℝ)) ↔ CliqueBlocks G := by
  refine ⟨fun h => ?_, fun blocks => realization conn (incidence_isTree conn blocks)⟩
  apply (zero_iff_cliqueBlocks conn).mp; intro x y z t; exact_mod_cast h.fourPointCondition x y z t

/-- **Incidence-tree criterion for block graphs.** For connected finite graphs, the
vertex–maximal-clique incidence graph is a tree exactly when all blocks are complete. Mere
existence of a clique tree on the maximal cliques of a chordal graph is a different condition.

Source: Wu and Zhang, [p. 4](https://arxiv.org/pdf/0910.3544v3#page=4); canonical tree criterion derived here. -/
public theorem incidence_tree_iff [Finite V] {G : SimpleGraph V} (conn : G.Connected) :
    (incidence G).IsTree ↔ CliqueBlocks G :=
  ⟨fun tree => (treeMetric_iff_cliqueBlocks conn).mp (realization conn tree), incidence_isTree conn⟩

/-- **Identify the block nodes.** In a connected block graph the maximal cliques are
exactly the maximal induced pieces with no internal cut vertex, including bridge blocks.
Thus the extra nodes used in the canonical realization really do index the blocks.

Source: Wu and Zhang, [p. 4](https://arxiv.org/pdf/0910.3544v3#page=4), complete blocks. -/
public theorem block_iff_maximalClique [Finite V] {G : SimpleGraph V} (conn : G.Connected)
    (blocks : CliqueBlocks G) (S : Set V) : Maximal (NoCut G) S ↔ Maximal G.IsClique S := by
  constructor
  · intro h
    refine ⟨blocks S h, ?_⟩; intro T cl sub; exact h.2 (piece_of_clique (h.1.1.mono sub) cl) sub
  · intro h
    refine ⟨piece_of_clique (member conn.nonempty (⟨S, h⟩ : K G)) h.1, ?_⟩
    intro T cut sub; exact h.2 (clique_of_piece blocks cut) sub

/-- **A unique predecessor in each distance layer.** With a fixed root, each nonroot vertex
of a connected zero-hyperbolic graph has exactly one neighbor one step closer to the root.

Source: Wu and Zhang, [four-point condition, pp. 3–4](https://arxiv.org/pdf/0910.3544v3#page=4); rooted-layer consequence derived here. -/
public theorem unique_parent {G : SimpleGraph V} (conn : G.Connected) (zero : Zero G) {r v : V}
    (ne : v ≠ r) : ∃! p, G.Adj v p ∧ G.dist r p + 1 = G.dist r v := by
  obtain ⟨p, vp, step⟩ := first conn ne
  rw [dist_comm (u := v) (v := r), dist_comm (u := p) (v := r)] at step
  refine ⟨p, ⟨vp, by omega⟩, ?_⟩
  rintro q ⟨vq, dq⟩
  have h := zero r v p q
  rw [dist_eq_one_iff_adj.mpr vq, dist_eq_one_iff_adj.mpr vp] at h; have d : G.dist p q = 0 := by
    omega
  exact (conn.dist_eq_zero_iff.mp d).symm

/-- **Adjacent vertices at equal depth share their parent.** In a connected graph with
zero-hyperbolic vertex distances, a parent edge extends to a triangle with any neighbor
at the same depth as its child.

Source: Wu and Zhang, [four-point condition, pp. 3–4](https://arxiv.org/pdf/0910.3544v3#page=4); rooted-layer consequence derived here. -/
public theorem common_parent {G : SimpleGraph V} (conn : G.Connected) (zero : Zero G) {r u v p :
    V} (edge : G.Adj u v) (depth : G.dist r u = G.dist r v) (up : G.Adj u p)
      (parent : G.dist r p + 1 = G.dist r u) : G.Adj v p := by
  have h := zero r u p v
  rw [dist_eq_one_iff_adj.mpr edge, dist_eq_one_iff_adj.mpr up] at h; have ne : p ≠ v := by
    rintro rfl; omega
  have pos := conn.pos_dist_of_ne ne; have d : G.dist p v = 1 := by omega
  exact (dist_eq_one_iff_adj.mp d).symm

/-- **Neighbors split into cliques at a deleted vertex.** In a finite graph in which every
block is a clique, two distinct neighbors of a vertex lie in the same component after its
deletion if and only if they are adjacent. In particular, the children of a common parent
in a connected block graph induce a disjoint union of cliques.

Source: Wu and Zhang, [p. 4](https://arxiv.org/pdf/0910.3544v3#page=4); component test derived here from absence of noncomplete blocks. -/
public theorem neighbors_after_deletion [Finite V] {G : SimpleGraph V} (blocks :
    CliqueBlocks G) {c a b : V} (ca : G.Adj c a) (cb : G.Adj c b) (ne : a ≠ b) : (G.induce
      {v | v ≠ c}).Reachable ⟨a, ca.ne.symm⟩ ⟨b, cb.ne.symm⟩ ↔ G.Adj a b :=
        ⟨fun r => gate blocks ca cb ne (inJ.mp r), fun e => (show (G.induce {v | v ≠ c}).Adj ⟨a,
          ca.ne.symm⟩ ⟨b, cb.ne.symm⟩ from e).reachable⟩

/-- **Reachability within a fixed radius.** A Boolean recurrence either takes no further
step or starts with an edge and uses the remaining budget. No connectedness assumption is
used by this finite calculation.

Source: Wu and Zhang, [shortest-path metric, p. 1](https://arxiv.org/pdf/0910.3544v3#page=1); finite metric evaluator. -/
@[expose] public def within [Fintype V] [DecidableEq V] (G :
    SimpleGraph V) [DecidableRel G.Adj] : ℕ → V → V → Bool
  | 0, u, v => decide (u = v)
  | k + 1, u, v => decide (u = v ∨ ∃ w, G.Adj u w ∧ within G k w v = true)

private lemma within_ok [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k :
    ℕ) (u v : V) : within G k u v = true ↔ ∃ p : G.Walk u v, p.length ≤ k := by
  induction k generalizing u with
  | zero =>
    rw [within, decide_eq_true_eq]; constructor
    · rintro rfl; exact ⟨.nil, by simp⟩
    · rintro ⟨p, len⟩; cases p with
      | nil => rfl
      | cons _ _ => simp at len
  | succ k ih =>
    rw [within, decide_eq_true_eq]; constructor
    · rintro (rfl | ⟨w, h, ok⟩); · exact ⟨.nil, by simp⟩
      obtain ⟨p, len⟩ := (ih w).mp ok; exact ⟨.cons h p, by simp; omega⟩
    · rintro ⟨p, len⟩; cases p with
      | nil => exact Or.inl rfl
      | cons h q => exact Or.inr ⟨_, h, (ih _).mpr ⟨q, by simpa using len⟩⟩

/-- **Finite table of vertex distances.** Minimize over successful radii below the
number of vertices. An unreachable pair gets the same zero default as `SimpleGraph.dist`;
the four-point characterization is restricted to connected graphs.

Source: Wu and Zhang, [p. 1](https://arxiv.org/pdf/0910.3544v3#page=1), shortest-path vertex metric. -/
@[expose] public def distance [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : ℕ :=
  let S := (Finset.range (Fintype.card V)).filter (fun k => within G k u v = true)
  if h : S.Nonempty then S.min' h else 0

/-- **Agreement of computed and graph distances.** Minimizing successful radii gives the
length of a shortest walk. A shortest reachable path is simple, so the finite search bound
loses no pair.

Source: Wu and Zhang, [p. 1](https://arxiv.org/pdf/0910.3544v3#page=1); finite evaluation derived here. -/
public theorem distance_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : distance G u v = G.dist u v := by
  let S := (Finset.range (Fintype.card V)).filter (fun k => within G k u v = true)
  change (if h : S.Nonempty then S.min' h else 0) = _
  by_cases reach : G.Reachable u v
  · obtain ⟨p, path, len⟩ := reach.exists_path_of_dist
    have m : G.dist u v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (len ▸ path.length_lt),
      (within_ok ..).mpr ⟨p, len.le⟩⟩
    rw [dite_eq_left ⟨_, m⟩]
    apply le_antisymm (S.min'_le _ m)
    obtain ⟨q, hq⟩ := (within_ok ..).mp (Finset.mem_filter.mp (S.min'_mem ⟨_, m⟩)).2
    exact (G.dist_le q).trans hq
  · have h : ¬S.Nonempty := by
      rintro ⟨k, m⟩
      obtain ⟨p, _⟩ := (within_ok ..).mp (Finset.mem_filter.mp m).2; exact reach p.reachable
    rw [dite_eq_right h, G.dist_eq_zero_of_not_reachable reach]

/-- **Four-point certificate check.** Test the three pairings through all orders of the
four vertices. A failure can be demonstrated by four labels and their six graph distances.

Source: Wu and Zhang, [pp. 1, 4](https://arxiv.org/pdf/0910.3544v3#page=4), zero-hyperbolicity criterion. -/
@[expose] public def check [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Bool := decide (∀ a b c d : V, distance G a b + distance G c d ≤
      max (distance G a c + distance G b d) (distance G a d + distance G b c))

/-- **Correctness of the block graph check.** On connected inputs, accepting all quadruples
is equivalent to all the actual blocks being complete. The check does not guess a tree or
assume a block decomposition supplied by its caller.

Source: Wu and Zhang, [p. 4](https://arxiv.org/pdf/0910.3544v3#page=4), block graphs and the four-point metric. -/
public theorem check_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (conn : G.Connected) : check G = true ↔ CliqueBlocks G := by
  rw [← zero_iff_cliqueBlocks conn]; simp only [check, decide_eq_true_eq, distance_eq, Zero]

end SimpleGraph.BlockMetric
