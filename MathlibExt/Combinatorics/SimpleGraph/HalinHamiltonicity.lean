/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.List.Chain
import Mathlib.Data.List.Perm.Basic

/-!
# Hamiltonian cycles of Halin graphs

Root a plane tree at a distinguished leaf. After deleting this leaf, each internal
vertex has a parent and at least two **ordered** children. Reading the leaves of each
child subtree in succession gives the outer-face order; it is not a free permutation.
An open subtree has three ports: the top vertex and the two extreme leaves. We build a
spanning path for each pair of ports. Restoring the distinguished leaf closes any one
of the three paths, so either of the rim edges or the tree edge there may be omitted.
-/
namespace SimpleGraph.Halin
open List Function
universe u
variable {V : Type u}

mutual
/-- **Ordered subtree of a reduced plane tree.** A leaf has no child and an
internal vertex has an ordered fan of at least two. The parent, outside this subtree,
provides the remaining incidence of an internal vertex.

Source: Eppstein, [*Simple Recognition of Halin Graphs and Their Generalizations*, §1, p. 1](https://arxiv.org/pdf/1502.05334v2#page=1), plane tree without degree-two vertices. -/
public inductive Plane (V : Type u) where
  /-- A single labeled leaf. -/
  | leaf (label : V)
  /-- A labeled internal vertex with its ordered children. -/
  | node (label : V) (children : Fan V)

/-- **Nonbinary ordered fan.** Begin with two child subtrees and append as many
further child subtrees as needed. No upper bound on the degree is imposed.

Source: Eppstein, [§1, p. 1](https://arxiv.org/pdf/1502.05334v2#page=1), cyclic order supplied by the plane embedding. -/
public inductive Fan (V : Type u) where
  /-- The first two ordered child subtrees. -/
  | pair (left right : Plane V)
  /-- Append one more child to the right of this fan. -/
  | snoc (prefixFan : Fan V) (lastChild : Plane V)
end

/-- **Labeled layout of an open subtree.** The preorder contains its top followed
by the descendant list. Leaves are listed in contour order, and stems are exactly
the directed parent-to-child pairs, before any rim edges are added.

Source: Eppstein, [§1, p. 1](https://arxiv.org/pdf/1502.05334v2#page=1); the explicit rooted layout is used here. -/
public structure Layout (V : Type*) where
  /-- Vertex incident to the outside parent. -/
  root : V
  /-- First leaf on the contour interval. -/
  lo : V
  /-- Last leaf on the contour interval. -/
  hi : V
  /-- All descendants in preorder, omitting the top. -/
  below : List V
  /-- Leaves in the given plane order. -/
  leaves : List V
  /-- Parent-to-child edges, not including the incoming edge at the top. -/
  stems : List (V × V)

/-- **Preorder vertex listing.** On an injectively labeled presentation it visits
every subtree vertex exactly once.

Source: Eppstein, [§1, p. 1](https://arxiv.org/pdf/1502.05334v2#page=1), spanning plane tree. -/
@[expose] public def Layout.vertices (A : Layout V) := A.root :: A.below

/-- **Lists used to splice routes through an ordered subtree.** For the routes built from a
subtree with distinct labels, the first two paths run from its top to its extreme leaves,
and the third joins the extreme leaves through the whole subtree. At a fan, the bypass visits
the descendants without the top. A raw `Routes` record need not satisfy these properties.

Source: Eppstein, [Thm. 4, Fig. 3, pp. 6–7](https://arxiv.org/pdf/1502.05334v2#page=6), local tour expansion; this ordered-fan path invariant is derived here. -/
public structure Routes (V : Type*) where
  /-- From the top to the leftmost leaf. -/
  left : List V
  /-- From the top to the rightmost leaf. -/
  right : List V
  /-- From leftmost to rightmost through the top. -/
  across : List V
  /-- Left-to-right through descendants only, or empty at a leaf. -/
  bypass : List V

/-- **Leaf layout.** Local assembly in the ordered-tree construction.

Source: Eppstein, [§1 and Thm. 4, pp. 1, 6–7](https://arxiv.org/pdf/1502.05334v2#page=6); the explicit layout and route recurrences are derived here. -/
@[expose] public def layLeaf (x : V) : Layout V := ⟨x, x, x, [], [x], []⟩
/-- **Layout at a parent of two subtrees.** Local assembly in the ordered-tree construction.

Source: Eppstein, [§1 and Thm. 4, pp. 1, 6–7](https://arxiv.org/pdf/1502.05334v2#page=6); the explicit layout and route recurrences are derived here. -/
@[expose] public def layPair (x : V) (A B : Layout V) : Layout V :=
  ⟨x, A.lo, B.hi, A.vertices ++ B.vertices, A.leaves ++ B.leaves, (x, A.root) :: (x, B.root) ::
    (A.stems ++ B.stems)⟩
/-- **Extension of a fan layout at its right boundary.** Local assembly in the ordered-tree
construction.

Source: Eppstein, [§1 and Thm. 4, pp. 1, 6–7](https://arxiv.org/pdf/1502.05334v2#page=6); the explicit layout and route recurrences are derived here. -/
@[expose] public def layAdd (A B : Layout V) : Layout V :=
  ⟨A.root, A.lo, B.hi, A.below ++ B.vertices, A.leaves ++ B.leaves, (A.root, B.root) ::
    (A.stems ++ B.stems)⟩
/-- **Routes at a leaf.** Local assembly in the ordered-tree construction.

Source: Eppstein, [§1 and Thm. 4, pp. 1, 6–7](https://arxiv.org/pdf/1502.05334v2#page=6); the explicit layout and route recurrences are derived here. -/
@[expose] public def leafRoutes (x : V) : Routes V := ⟨[x], [x], [x], []⟩
/-- **Two-child route expansion.** Local assembly in the ordered-tree construction.

Source: Eppstein, [§1 and Thm. 4, pp. 1, 6–7](https://arxiv.org/pdf/1502.05334v2#page=6); the explicit layout and route recurrences are derived here. -/
@[expose] public def pairRoutes (x : V) (a b : Routes V) : Routes V :=
  ⟨x :: (b.left ++ a.across.reverse), x :: (a.right ++ b.across), a.left.reverse ++ x :: b.right,
    a.across ++ b.across⟩
/-- **Additional-child route expansion.** Local assembly in the ordered-tree construction.

Source: Eppstein, [§1 and Thm. 4, pp. 1, 6–7](https://arxiv.org/pdf/1502.05334v2#page=6); the explicit layout and route recurrences are derived here. -/
@[expose] public def addRoutes (x : V) (a b : Routes V) : Routes V :=
  ⟨x :: (b.left ++ a.bypass.reverse), a.right ++ b.across, a.across ++ b.across,
    a.bypass ++ b.across⟩

mutual
/-- **Layout obtained from the ordered tree.** Concatenation is always in the
input child order. Neither the vertex set nor the rim order is taken from a proposed tour.

Source: Eppstein, [§1, p. 1](https://arxiv.org/pdf/1502.05334v2#page=1). -/
@[expose] public def layout : Plane V → Layout V
  | .leaf x => layLeaf x
  | .node x f => fanLayout x f

/-- **Layout at a branching vertex.** Each new child adds precisely one stem
at the parent and its own contour interval at the end of the leaf list.

Source: Eppstein, [§1, p. 1](https://arxiv.org/pdf/1502.05334v2#page=1). -/
@[expose] public def fanLayout (x : V) : Fan V → Layout V
  | .pair a b => layPair x (layout a) (layout b)
  | .snoc f b => layAdd (fanLayout x f) (layout b)
end
mutual
/-- **Compute the spanning routes of a subtree.** At a leaf all three ports
coincide. At a branch, splice the routes computed for its ordered child subtrees.

Source: Eppstein, [Thm. 4, pp. 6–7](https://arxiv.org/pdf/1502.05334v2#page=6); this direct subtree algorithm does not first compute D3 reductions. -/
@[expose] public def routes : Plane V → Routes V
  | .leaf x => leafRoutes x
  | .node x f => fanRoutes x f

/-- **Splice an ordered fan of arbitrary arity.** Keep the left-to-right bypass
so an additional child can enter the old children from the right without revisiting
the parent. A binary-only construction would miss this case.

Source: Eppstein, [§1 and Thm. 4, pp. 6–7](https://arxiv.org/pdf/1502.05334v2#page=6); the four-route splicing rule is derived here. -/
@[expose] public def fanRoutes (x : V) : Fan V → Routes V
  | .pair a b => pairRoutes x (routes a) (routes b)
  | .snoc f b => addRoutes x (fanRoutes x f) (routes b)
end

private def Ends (l : List V) (x y : V) := l.head?=some x ∧ l.getLast?=some y
private lemma joinEnds {l k : List V} {x y z w} (a : Ends l x y) (b : Ends k z w) : Ends
    (l ++ k) x w := by
  exact ⟨by simp [List.head?_append, a.1], by simp [List.getLast?_append, b.2]⟩
private lemma revEnds {l : List V} {x y} (a : Ends l x y) : Ends l.reverse y x := by
  simpa [Ends] using And.intro a.2 a.1
private def Fits (G : SimpleGraph V) (A : Layout V) :=
    (∀ e ∈ A.stems, G.Adj e.1 e.2) ∧ A.leaves.IsChain G.Adj
private def Route (G : SimpleGraph V) (a b : V) (l ref : List V) :=
    Ends l a b ∧ l.IsChain G.Adj ∧ l.Perm ref
private lemma atom (G : SimpleGraph V) (x : V) : Route G x x [x] [x] :=
    ⟨⟨rfl, rfl⟩, by simp, .refl _⟩
private lemma concatR {G : SimpleGraph V} {x y z w : V} {l k a b : List V} (p :
    Route G x y l a) (q : Route G z w k b) (bridge : G.Adj y z) : Route G x w (l ++ k) (a ++ b) :=
      by
  refine ⟨joinEnds p.1 q.1, p.2.1.append q.2.1 ?_, p.2.2.append q.2.2⟩
  intro u um v vm
  rw [p.1.2] at um
  rw [q.1.1] at vm
  obtain rfl := Option.mem_some_iff.mp um; obtain rfl := Option.mem_some_iff.mp vm; exact bridge
private lemma reverseR {G : SimpleGraph V} {x y : V} {l a : List V} (p : Route G x y l a) :
    Route G y x l.reverse a :=
  ⟨revEnds p.1, List.isChain_reverse.mpr (p.2.1.imp fun _ _ e => e.symm),
    l.reverse_perm.trans p.2.2⟩
private lemma reorder {G : SimpleGraph V} {x y : V} {l a b : List V} (p : Route G x y l a)
    (perm : a.Perm b) : Route G x y l b := ⟨p.1, p.2.1, p.2.2.trans perm⟩
private def Good (G : SimpleGraph V) (A : Layout V) (a : Routes V) :=
    Route G A.root A.lo a.left A.vertices ∧ Route G A.root A.hi a.right A.vertices ∧
      Route G A.lo A.hi a.across A.vertices
private def Full (G : SimpleGraph V) (A : Layout V) (a : Routes V) :=
    Good G A a ∧ Route G A.lo A.hi a.bypass A.below
private lemma bridge {G : SimpleGraph V} {A B : Layout V} (ae : Ends A.leaves A.lo A.hi) (be :
    Ends B.leaves B.lo B.hi) (h : (A.leaves ++ B.leaves).IsChain G.Adj) : G.Adj A.hi B.lo :=
  (List.isChain_append.mp h).2.2 _ (by rw [ae.2]; rfl) _ (by rw [be.1]; rfl)
private lemma pairGood {G : SimpleGraph V} (x : V) {A B : Layout V} {a b : Routes V} (pa :
    Good G A a) (pb : Good G B b) (xa : G.Adj x A.root) (xb : G.Adj x B.root)
      (ab : G.Adj A.hi B.lo) : Full G (layPair x A B) (pairRoutes x a b) := by
  have l := concatR (atom G x) (concatR pb.1 (reverseR pa.2.2) ab.symm) xb
  have r := concatR (atom G x) (concatR pa.2.1 pb.2.2 ab) xa
  -- Connect the left and right subtrees through their common parent, using
  -- its two stems instead of the contour seam.
  have mid := concatR (reverseR pa.1) (concatR (atom G x) pb.2.1 xb) xa.symm
  exact ⟨⟨reorder l (List.Perm.cons x (show (B.vertices ++ A.vertices).Perm
    (A.vertices ++ B.vertices) from List.perm_append_comm)), r, reorder mid
      (List.perm_middle ..)⟩, concatR pa.2.2 pb.2.2 ab⟩
private lemma addGood {G : SimpleGraph V} {A B : Layout V} {a b : Routes V} (pa : Full G A a)
    (pb : Good G B b) (xb : G.Adj A.root B.root) (ab : G.Adj A.hi B.lo) : Full G (layAdd A B)
      (addRoutes A.root a b) := by
  -- For a return to the old first leaf, enter the appended child by its
  -- stem, cross the seam backwards, then use the old fan without its top.
  have l := concatR (atom G A.root) (concatR pb.1 (reverseR pa.2) ab.symm) xb
  exact ⟨⟨reorder l (List.Perm.cons A.root (show (B.vertices ++ A.below).Perm
    (A.below ++ B.vertices) from List.perm_append_comm)), concatR pa.1.2.1 pb.2.2 ab,
      concatR pa.1.2.2 pb.2.2 ab⟩, concatR pa.2 pb.2.2 ab⟩


private def Sound (A : Layout V) (a : Routes V) := Ends A.leaves A.lo A.hi ∧ ∀ G :
    SimpleGraph V, Fits G A → Good G A a
private def FanSound (x : V) (A : Layout V) (a : Routes V) :=
    A.root = x ∧ Ends A.leaves A.lo A.hi ∧ ∀ G : SimpleGraph V, Fits G A → Full G A a
private lemma pair_sound (x : V) {A B : Layout V} {a b : Routes V} (sa : Sound A a) (sb :
    Sound B b) : FanSound x (layPair x A B) (pairRoutes x a b) := by
  refine ⟨rfl, joinEnds sa.1 sb.1, ?_⟩; intro G h
  have chain := List.isChain_append.mp h.2
  have fa : Fits G A := ⟨fun e em => h.1 _ (by simp [layPair, em]), chain.1⟩
  have fb : Fits G B := ⟨fun e em => h.1 _ (by simp [layPair, em]), chain.2.1⟩
  exact pairGood x (sa.2 G fa) (sb.2 G fb) (h.1 (x, A.root) (by simp [layPair])) (h.1 (x, B.root)
    (by simp [layPair])) (bridge sa.1 sb.1 h.2)
private lemma snoc_sound (x : V) {A B : Layout V} {a b : Routes V} (sa : FanSound x A a) (sb :
    Sound B b) : FanSound x (layAdd A B) (addRoutes x a b) := by
  obtain rfl := sa.1; refine ⟨rfl, joinEnds sa.2.1 sb.1, ?_⟩; intro G h
  have chain := List.isChain_append.mp h.2
  have fa : Fits G A := ⟨fun e em => h.1 _ (by simp [layAdd, em]), chain.1⟩
  have fb : Fits G B := ⟨fun e em => h.1 _ (by simp [layAdd, em]), chain.2.1⟩
  exact addGood (sa.2.2 G fa) (sb.2 G fb) (h.1 (A.root, B.root) (by simp [layAdd]))
    (bridge sa.2.1 sb.1 h.2)
mutual
private theorem tree_sound : (t : Plane V) → Sound (layout t) (routes t)
  | .leaf x => ⟨⟨rfl, rfl⟩, fun G _ => ⟨atom G x, atom G x, atom G x⟩⟩
  | .node x f => let hs := fan_sound x f; ⟨hs.2.1, fun G h => (hs.2.2 G h).1⟩
private theorem fan_sound (x : V) : (f : Fan V) → FanSound x (fanLayout x f) (fanRoutes x f)
  | .pair a b => pair_sound x (tree_sound a) (tree_sound b)
  | .snoc f b => snoc_sound x (fan_sound x f) (tree_sound b)
end

private def Actual (A : Layout V) := A.leaves.Sublist A.vertices ∧ A.stems.length = A.below.length ∧
    (A.vertices.Nodup → ∀ e ∈ A.stems, e.1 ≠ e.2) ∧
    ∀ G : SimpleGraph V, (∀ e ∈ A.stems, G.Adj e.1 e.2) → ∀ v ∈ A.vertices, G.Reachable A.root v
private def ActualFan (A : Layout V) := Actual A ∧ A.leaves.Sublist A.below ∧ 2 ≤ A.leaves.length
private lemma pair_actual (x : V) {A B : Layout V} (ha : Actual A) (hb : Actual B) (ae :
    A.leaves ≠ []) (be : B.leaves ≠ []) : ActualFan (layPair x A B) := by
  have sub := ha.1.append hb.1; have len : 2 ≤ (A.leaves ++ B.leaves).length := by
    have := List.length_pos_iff.mpr ae; have := List.length_pos_iff.mpr be; simp; omega
  refine ⟨⟨sub.cons _, ?_, ?_, ?_⟩, sub, len⟩
  · simp [layPair, Layout.vertices, ha.2.1, hb.2.1]; omega
  · intro nd e m; change (x :: (A.vertices ++ B.vertices)).Nodup at nd
    have rest := nd.of_cons; simp only [layPair, mem_cons, mem_append] at m
    rcases m with rfl | rfl | m | m
    · intro eq
      change x = A.root at eq; exact nd.notMem (List.mem_append_left _ (eq ▸ List.mem_cons_self))
    · intro eq
      change x = B.root at eq; exact nd.notMem (List.mem_append_right _ (eq ▸ List.mem_cons_self))
    · exact ha.2.2.1 rest.of_append_left e m
    · exact hb.2.2.1 rest.of_append_right e m
  · intro G adj v vm
    change v ∈ x :: (A.vertices ++ B.vertices) at vm; simp only [mem_cons, mem_append] at vm
    rcases vm with rfl | va | vb
    · exact .refl _
    · exact (adj (x, A.root) (by simp [layPair])).reachable.trans (ha.2.2.2 G (fun e m => adj _
        (by simp [layPair, m])) v va)
    · exact (adj (x, B.root) (by simp [layPair])).reachable.trans (hb.2.2.2 G (fun e m => adj _
        (by simp [layPair, m])) v vb)
private lemma add_actual {A B : Layout V} (ha : ActualFan A) (hb : Actual B) : ActualFan
    (layAdd A B) := by
  have sub := ha.2.1.append hb.1
  have len : 2 ≤ (A.leaves ++ B.leaves).length := by
    simp; have := ha.2.2; omega
  refine ⟨⟨sub.cons _, ?_, ?_, ?_⟩, sub, len⟩
  · simp [layAdd, Layout.vertices, ha.1.2.1, hb.2.1]; omega
  · intro nd e m
    change (A.vertices ++ B.vertices).Nodup at nd; simp only [layAdd, mem_cons, mem_append] at m
    rcases m with rfl | m | m
    · intro eq
      change A.root = B.root at eq
      exact (List.nodup_append'.mp nd).2.2 (List.mem_cons_self (a := A.root) (l :=
        A.below)) (eq ▸ List.mem_cons_self)
    · exact ha.1.2.2.1 nd.of_append_left e m
    · exact hb.2.2.1 nd.of_append_right e m
  · intro G adj v m
    change v ∈ A.vertices ++ B.vertices at m; rcases List.mem_append.mp m with m | m
    · exact ha.1.2.2.2 G (fun e em => adj _ (by simp [layAdd, em])) v m
    · exact (adj (A.root, B.root) (by simp [layAdd])).reachable.trans (hb.2.2.2 G
        (fun e em => adj _ (by simp [layAdd, em])) v m)
mutual
private theorem tree_actual : (t : Plane V) → Actual (layout t)
  | .leaf x => ⟨.refl _, rfl, fun _ _ m => (List.not_mem_nil m).elim, fun G _ v m =>
    by obtain rfl := List.mem_singleton.mp m; exact .refl _⟩
  | .node x f => (fan_actual x f).1
private theorem fan_actual (x : V) : (f : Fan V) → ActualFan (fanLayout x f)
  | .pair a b => by
    apply pair_actual x (tree_actual a) (tree_actual b)
    · intro h; have en := (tree_sound a).1.1; simp [h] at en
    · intro h; have en := (tree_sound b).1.1; simp [h] at en
  | .snoc f b => add_actual (fan_actual x f) (tree_actual b)
end

/-- **A labeled plane-tree presentation of a Halin graph.** The marked vertex is
a leaf; its neighbor is the top of the child fan. Every internal vertex has its
parent and at least two ordered children. Every finite reduced plane tree with an
internal vertex can be described this way by choosing any leaf and reading children
in the embedding order starting just after the parent edge.

Source: Eppstein, [§1, p. 1](https://arxiv.org/pdf/1502.05334v2#page=1), plane tree and its outer leaf cycle. -/
public structure Presentation (V : Type*) where
  /-- Distinguished leaf at which the output cycle starts. -/
  mark : V
  /-- Internal neighbor of the marked leaf. -/
  top : V
  /-- Ordered subtrees following the parent in the local rotation. -/
  fan : Fan V

/-- **Full vertex listing of the plane tree.** Keeping the labels makes it possible
to check coverage and distinctness before a tour is accepted.

Source: Eppstein, [§1, p. 1](https://arxiv.org/pdf/1502.05334v2#page=1). -/
@[expose] public def Presentation.vertices (h : Presentation V) := h.mark ::
    (fanLayout h.top h.fan).vertices

/-- **Actual outer contour.** Begin at the marked leaf, visit the ordered leaf
intervals, and return to the mark. No edge is added between nonconsecutive leaves.

Source: Eppstein, [§1, p. 1](https://arxiv.org/pdf/1502.05334v2#page=1). -/
@[expose] public def Presentation.rim (h : Presentation V) := h.mark ::
    ((fanLayout h.top h.fan).leaves ++ [h.mark])

/-- **The oriented tree edges, including the stem at the marked leaf.** Orienting
them away from the mark is a representation choice only; the final graph is simple
and undirected.

Source: Eppstein, [§1, p. 1](https://arxiv.org/pdf/1502.05334v2#page=1). -/
@[expose] public def Presentation.stems (h : Presentation V) := (h.mark, h.top) ::
    (fanLayout h.top h.fan).stems

/-- **Legitimate labels on the given vertex type.** The plane tree uses each vertex
once and uses all vertices, rather than merely specifying a spanning sublist of a
larger set of labels.

Source: Eppstein, [§1, p. 1](https://arxiv.org/pdf/1502.05334v2#page=1); explicit label validity is derived here. -/
@[expose] public def Presentation.Valid (h : Presentation V) := h.vertices.Nodup ∧ ∀ v :
    V, v ∈ h.vertices

/-- **Graph given by a finite undirected edge list.** Orientation and repetitions
in the input list do not affect the graph, and equal endpoints do not make a loop.

Source: Eppstein, [§1, p. 1](https://arxiv.org/pdf/1502.05334v2#page=1); the edge-list encoding is derived here. -/
@[expose] public def edgeGraph (edges : List (V × V)) : SimpleGraph V :=
  SimpleGraph.fromRel (fun x y => (x, y) ∈ edges)

/-- **Graph assembled from tree stems and the leaf contour.** Add the consecutive pairs
of the prescribed contour, including the wraparound. A valid presentation gives a Halin
graph on the full vertex type. This construction does not reject missing or repeated labels.

Source: Eppstein, [§1, p. 1](https://arxiv.org/pdf/1502.05334v2#page=1). -/
@[expose] public def Presentation.graph (h : Presentation V) := edgeGraph
    (h.stems ++ h.rim.zip h.rim.tail)


private lemma zipChain (l : List V) : l.IsChain (fun a b => (a, b) ∈ l.zip l.tail) := by
  induction l with
  | nil => simp
  | cons x l ih => cases l with
    | nil => simp
    | cons y l =>
      rw [List.isChain_cons_cons]
      exact ⟨List.mem_cons_self, ih.imp (fun _ _ h => List.mem_cons_of_mem _ h)⟩
private lemma zip_ne {l : List V} (h : l.IsChain (fun x y => x ≠ y)) {a b : V} (m :
    (a, b) ∈ l.zip l.tail) : a ≠ b := by
  induction l with
  | nil => simp at m
  | cons x l ih => cases l with
    | nil => simp at m
    | cons y l =>
      rcases List.mem_cons.mp m with eq | old
      · cases eq; exact (List.isChain_cons_cons.mp h).1
      · exact ih h.tail old
private lemma end_mem {l : List V} {a b : V} (h : Ends l a b) : a ∈ l ∧ b ∈ l :=
  ⟨List.mem_of_mem_head? (h.1 ▸ rfl), List.mem_of_mem_getLast? (h.2 ▸ rfl)⟩
private lemma closed_ne (x : V) {l : List V} {a b : V} (h : Ends l a b) (out : x ∉ l) (nd :
    l.Nodup) :
    (x :: (l ++ [x])).IsChain (fun u v => u ≠ v) := by
  have e : Ends (x :: l) x b := joinEnds (show Ends [x] x x from ⟨rfl, rfl⟩) h
  have n := List.nodup_cons.mpr ⟨out, nd⟩
  have c : (x :: l).IsChain (fun u v => u ≠ v) := n.isChain
  apply c.append (l₂ := [x]) (by simp); intro u um v vm; rw [e.2] at um
  obtain rfl := Option.mem_some_iff.mp um; obtain rfl := Option.mem_some_iff.mp vm
  exact fun eq => out (eq ▸ (end_mem h).2)
private lemma stem_ne (h : Presentation V) (v : h.Valid) : ∀ e ∈ h.stems, e.1 ≠ e.2 := by
  intro e m; let A := fanLayout h.top h.fan; have rt := (fan_sound h.top h.fan).1
  rcases List.mem_cons.mp m with rfl | em
  · change h.mark ≠ h.top
    intro eq; exact v.1.notMem (show h.mark ∈ A.vertices by rw [eq, ← rt]; exact List.mem_cons_self)
  · exact (fan_actual h.top h.fan).1.2.2.1 v.1.of_cons e em
private lemma fitsGraph (h : Presentation V) (valid : h.Valid) :
    let A := fanLayout h.top h.fan; let G := h.graph
    Fits G A ∧ G.Adj h.mark A.root ∧ G.Adj h.mark A.lo ∧ G.Adj h.mark A.hi := by
  let A := fanLayout h.top h.fan; let G := h.graph
  have en := (fan_sound h.top h.fan).2.1; have act := (fan_actual h.top h.fan).1
  have nd : A.leaves.Nodup := valid.1.of_cons.sublist act.1
  have out : h.mark ∉ A.leaves := fun m => valid.1.notMem (act.1.subset m)
  have ne := closed_ne h.mark en out nd
  have rim : h.rim.IsChain G.Adj := (zipChain h.rim).imp fun a b m => ⟨zip_ne ne m, Or.inl
    (List.mem_append_right _ m)⟩
  have stems (e : V × V) (m : e ∈ h.stems) : G.Adj e.1 e.2 :=
    ⟨stem_ne h valid e m, Or.inl (List.mem_append_left _ m)⟩
  have tail := rim.tail; change (A.leaves ++ [h.mark]).IsChain G.Adj at tail
  have ends : Ends (A.leaves ++ [h.mark]) A.lo h.mark :=
    joinEnds en (show Ends [h.mark] h.mark h.mark from ⟨rfl, rfl⟩)
  have left := rim.rel_head? (y := A.lo) (show A.lo ∈ (A.leaves ++ [h.mark]).head? from
    ends.1 ▸ rfl)
  have right := (List.isChain_append.mp tail).2.2 A.hi (show A.hi ∈ A.leaves.getLast? from
    en.2 ▸ rfl) h.mark rfl
  refine ⟨⟨fun e m => stems e (List.mem_cons_of_mem _ m), tail.left_of_append⟩, ?_, left,
    right.symm⟩
  change G.Adj h.mark (fanLayout h.top h.fan).root
  rw [(fan_sound h.top h.fan).1]; exact stems (h.mark, h.top) List.mem_cons_self

/-- **Boundary ports of the marked leaf.** The selected pair of incident edges
can be the two rim edges, the stem and the first-leaf edge, or the stem and the
last-leaf edge. The enumeration is by the edge omitted.

Source: Eppstein, [Fig. 3 and Thm. 4, pp. 6–7](https://arxiv.org/pdf/1502.05334v2#page=6); three-port choices are retained by the ordered-fan construction here. -/
public inductive Omit where
  /-- Use both rim edges at the mark. -/
  | stem
  /-- Use the tree edge and the edge to the rightmost leaf. -/
  | first
  /-- Use the tree edge and the edge to the leftmost leaf. -/
  | last
  deriving DecidableEq, Repr

/-- **Open route before closing at the marked leaf.** In a valid presentation its endpoints
are the two neighbors selected by the mode, and it visits every other label exactly once.
On unchecked labels, the computed list need not be a path or span the remaining vertices.

Source: Eppstein, [Thm. 4 and Fig. 3, pp. 6–7](https://arxiv.org/pdf/1502.05334v2#page=6); this is the explicit three-port witness. -/
@[expose] public def Presentation.path (h : Presentation V) (mode : Omit) : List V :=
  let a := fanRoutes h.top h.fan
  match mode with | .stem => a.across | .first => a.right | .last => a.left

/-- **Computed closed listing starting at the mark.** For a valid presentation it is a
Hamiltonian cycle with the requested boundary edge omitted. This raw function always
returns a list; use `tour?` to reject repeated labels or a missing vertex.

Source: Eppstein, [Thm. 4, pp. 6–7](https://arxiv.org/pdf/1502.05334v2#page=6), constructing a tour by local expansion. -/
@[expose] public def Presentation.tour (h : Presentation V) (mode : Omit) := h.mark ::
    (h.path mode ++ [h.mark])
private lemma ports (h : Presentation V) (ok : h.Valid) (mode : Omit) :
    let A := fanLayout h.top h.fan
    let a := match mode with | .stem => A.lo | _ => A.root
    let b := match mode with | .last => A.lo | _ => A.hi
    Route h.graph a b (h.path mode) A.vertices ∧ h.graph.Adj h.mark a ∧ h.graph.Adj b h.mark := by
  have fit := fitsGraph h ok; have good := ((fan_sound h.top h.fan).2.2 h.graph fit.1).1
  cases mode with
  | stem => exact ⟨good.2.2, fit.2.2.1, fit.2.2.2.symm⟩
  | first => exact ⟨good.2.1, fit.2.1, fit.2.2.2.symm⟩
  | last => exact ⟨good.1, fit.2.1, fit.2.2.1.symm⟩

/-- **Certified Hamiltonian cycle listing, for each boundary choice.** Consecutive
labels are adjacent, the endpoints coincide, and dropping the first mark gives a
permutation of the full vertex listing. The path has at least three edges.

Source: Eppstein, [Thm. 4 and proof, pp. 6–7](https://arxiv.org/pdf/1502.05334v2#page=6); the explicit certificate is proved here by induction over ordered fans. -/
public theorem tour_spec (h : Presentation V) (ok : h.Valid) (m : Omit) :
    (h.tour m).IsChain h.graph.Adj ∧ (h.tour m).head?=some h.mark ∧
      (h.tour m).getLast?=some h.mark ∧
    (h.tour m).tail.Perm h.vertices ∧ 3 ≤ (h.tour m).length - 1 := by
  have p := ports h ok m; let A := fanLayout h.top h.fan
  have mid := concatR (atom h.graph h.mark) p.1 p.2.1
  have all := concatR mid (atom h.graph h.mark) p.2.2
  have perm : (h.path m ++ [h.mark]).Perm h.vertices :=
    (p.1.2.2.append_right _).trans List.perm_append_comm
  have nb := (fan_actual h.top h.fan).2.1.length_le; have lb := (fan_actual h.top h.fan).2.2
  have len := perm.length_eq
  change (h.path m ++ [h.mark]).length = (h.mark :: A.root :: A.below).length at len
  change (h.mark :: (h.path m ++ [h.mark])).IsChain _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨all.2.1, rfl, all.1.2, perm, ?_⟩
  simp only [Presentation.tour, List.length_cons, List.length_append] at *
  change 2 ≤ A.leaves.length at lb; change A.leaves.length ≤ A.below.length at nb; omega

/-- **Hamiltonicity of the presented Halin graph.** A valid leaf-rooted plane tree
with at least one internal vertex and no degree-two vertices, plus the cycle through
its leaves in contour order, has a Hamiltonian cycle in Mathlib's sense.

Source: Eppstein, [§1, p. 1 and Thm. 4, pp. 6–7](https://arxiv.org/pdf/1502.05334v2#page=6). -/
public theorem hamiltonian [Fintype V] [DecidableEq V] (h : Presentation V) (ok : h.Valid) :
    h.graph.IsHamiltonian := by
  let t := h.tour .stem; have cert := tour_spec h ok .stem; have ne : t ≠ [] := List.cons_ne_nil _ _
  apply IsHamiltonian.of_cyclic_list h.graph t ne _ cert.1 (cert.2.2.2.1.nodup_iff.mpr ok.1)
    (fun v => cert.2.2.2.1.mem_iff.mpr (ok.2 v)) cert.2.2.2.2
  have a := cert.2.1; have b := cert.2.2.1
  rw [List.head?_eq_some_head ne] at a
  rw [List.getLast?_eq_some_getLast ne] at b
  exact (Option.some.inj a).trans (Option.some.inj b).symm

/-- **Halin graphs on a given vertex type.** Rooting the underlying plane tree
at a leaf specifies one marked leaf, its internal neighbor and an ordered fan at
each internal vertex. Equality with the resulting stem-and-contour graph is required,
not just the presence of an arbitrary cycle through the leaves.

Source: Eppstein, [§1, p. 1](https://arxiv.org/pdf/1502.05334v2#page=1), definition of Halin graphs. -/
@[expose] public def IsHalin (G : SimpleGraph V) := ∃ h : Presentation V, h.Valid ∧ h.graph = G

/-- **Every Halin graph is Hamiltonian.** The input is any labeled simple graph
admitting a valid plane-tree presentation. No degree bound other than exclusion of
degree two is imposed on its underlying tree.

Source: Eppstein, [§1 and Thm. 4, pp. 1, 6–7](https://arxiv.org/pdf/1502.05334v2#page=6). -/
public theorem isHamiltonian_of_isHalin [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hg :
    IsHalin G) : G.IsHamiltonian := by
  obtain ⟨h, valid, rfl⟩ := hg; exact hamiltonian h valid


/-- **Underlying tree before adding the rim.** Use exactly the undirected stem
edges of the presentation. Its vertex set is the same as that of the completed graph.

Source: Eppstein, [§1, p. 1](https://arxiv.org/pdf/1502.05334v2#page=1). -/
@[expose] public def Presentation.tree (h : Presentation V) := edgeGraph h.stems
private lemma tree_connected (h : Presentation V) (ok : h.Valid) : h.tree.Connected := by
  let A := fanLayout h.top h.fan; have rt := (fan_sound h.top h.fan).1
  have edges (e : V × V) (m : e ∈ h.stems) : h.tree.Adj e.1 e.2 := ⟨stem_ne h ok e m, Or.inl m⟩
  apply h.tree.connected_iff_exists_forall_reachable.mpr ⟨h.mark, ?_⟩; intro v
  rcases List.mem_cons.mp (ok.2 v) with rfl | m; · exact .refl _
  have start := (edges (h.mark, h.top) List.mem_cons_self).reachable
  rw [← rt] at start
  exact start.trans ((fan_actual h.top h.fan).1.2.2.2 h.tree (fun e em => edges e
    (List.mem_cons_of_mem _ em)) v m)
private abbrev unord (e : V × V) := s(e.1, e.2)
private lemma stem_size [Fintype V] (h : Presentation V) (ok : h.Valid) :
    h.stems.length + 1 = Fintype.card V := by
  classical
  have all : h.vertices.toFinset = Finset.univ := Finset.eq_univ_of_forall
    (fun v => List.mem_toFinset.mpr (ok.2 v))
  have card := congrArg Finset.card all
  rw [List.toFinset_card_of_nodup ok.1, Finset.card_univ] at card
  rw [← card]
  simp [Presentation.vertices, Presentation.stems, Layout.vertices, (fan_actual h.top h.fan).1.2.1]
private lemma tree_edges [Fintype V] [DecidableEq V] (h : Presentation V) (ok :
    h.Valid) [DecidableRel h.tree.Adj] :
    h.tree.edgeFinset = (h.stems.map unord).toFinset ∧ (h.stems.map unord).Nodup := by
  let L := h.stems.map unord
  have sub : h.tree.edgeFinset ⊆ L.toFinset := by
    intro e; induction e using Sym2.inductionOn with | _ x y =>
      intro m; have edge : h.tree.Adj x y := h.tree.mem_edgeFinset.mp m
      apply List.mem_toFinset.mpr; rcases edge.2 with xy | yx
      · exact List.mem_map.mpr ⟨(x, y), xy, rfl⟩
      · exact List.mem_map.mpr ⟨(y, x), yx, Sym2.eq_swap⟩
  have low := (tree_connected h ok).card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← h.tree.edgeFinset_card] at low
  have large := stem_size h ok; have len : L.length = h.stems.length := List.length_map _
  have le := L.toFinset_card_le; have lb := Finset.card_le_card sub
  have eq : h.tree.edgeFinset = L.toFinset := Finset.eq_of_subset_of_card_le sub (by omega)
  exact ⟨eq, Multiset.toFinset_card_eq_card_iff_nodup.mp (show L.toFinset.card = L.length by omega)⟩

/-- **The stems really form a spanning tree.** Connectivity is proved by walking
down the construction; the number of distinct stem edges is then forced by the
`|V|−1` bound. No hypothesis that the supplied pair list already forms a tree is used.

Source: Eppstein, [§1, p. 1](https://arxiv.org/pdf/1502.05334v2#page=1); verification of this tree representation is derived here. -/
public theorem underlying_isTree [Finite V] (h : Presentation V) (ok : h.Valid) : h.tree.IsTree :=
    by
  classical
  let _ := Fintype.ofFinite V
  have ed := tree_edges h ok
  apply isTree_iff_connected_and_card.mpr; refine ⟨tree_connected h ok, ?_⟩
  rw [Nat.card_eq_fintype_card, ← h.tree.edgeFinset_card, ed.1, List.toFinset_card_of_nodup ed.2,
    List.length_map, Nat.card_eq_fintype_card]
  exact stem_size h ok

section Degrees
variable [DecidableEq V]
private abbrev outgoing (A : Layout V) (v : V) := (A.stems.map Prod.fst).count v
private def Census (A : Layout V) := (A.stems.map Prod.snd).Perm A.below ∧
  ∀ v, (outgoing A v = 0 ∧ A.leaves.count v = A.vertices.count v) ∨
    (2 ≤ outgoing A v ∧ A.leaves.count v < A.vertices.count v)
private lemma pair_census (x : V) {A B : Layout V} (a : Census A) (b : Census B) :
    Census (layPair x A B) ∧ 2 ≤ outgoing (layPair x A B) x := by
  have p : (A.root :: B.root :: (A.stems.map Prod.snd ++ B.stems.map Prod.snd)).Perm
    (A.vertices ++ B.vertices) :=
    List.Perm.cons _ ((List.perm_middle ..).symm.trans (a.1.append (.cons _ b.1)))
  refine ⟨⟨by simpa [layPair] using p, ?_⟩, ?_⟩
  · intro v; have av := a.2 v; have bv := b.2 v
    change (_ = 0 ∧ (A.leaves ++ B.leaves).count v = (x :: (A.vertices ++ B.vertices)).count v) ∨ _
    by_cases eq : x = v <;> simp [outgoing, layPair, Layout.vertices, List.count_cons,
      List.count_append, eq, beq_iff_eq] at * <;> omega
  · simp [outgoing, layPair]
private lemma add_census {A B : Layout V} (a : Census A) (high : 2 ≤ outgoing A A.root) (b :
    Census B) :
    Census (layAdd A B) ∧ 2 ≤ outgoing (layAdd A B) A.root := by
  have p : (B.root :: (A.stems.map Prod.snd ++ B.stems.map Prod.snd)).Perm
    (A.below ++ B.vertices) :=
    (List.perm_middle ..).symm.trans (a.1.append (.cons _ b.1))
  refine ⟨⟨by simpa [layAdd] using p, ?_⟩, ?_⟩
  · intro v; have av := a.2 v; have bv := b.2 v
    by_cases eq : A.root = v
    · subst v
      simp [outgoing, layAdd, Layout.vertices, List.count_cons, List.count_append] at *; omega
    · simp [outgoing, layAdd, Layout.vertices, List.count_cons, List.count_append, eq,
        beq_iff_eq] at *
      omega
  · simp [outgoing, layAdd, List.count_append] at *; omega
mutual
private theorem census : (t : Plane V) → Census (layout t)
  | .leaf _ => ⟨.refl _, fun _ => Or.inl ⟨rfl, rfl⟩⟩
  | .node x f => (fan_census x f).1
private theorem fan_census (x : V) : (f : Fan V) → Census (fanLayout x f) ∧ 2 ≤ outgoing
    (fanLayout x f) x
  | .pair a b => pair_census x (census a) (census b)
  | .snoc f b => by
    have a := fan_census x f; have eq := (fan_sound x f).1
    have high : 2 ≤ outgoing (fanLayout x f) (fanLayout x f).root := by rw [eq]; exact a.2
    have bigger := add_census a.1 high (census b)
    refine ⟨bigger.1, ?_⟩; change 2 ≤ outgoing (layAdd (fanLayout x f) (layout b)) x
    exact (congrArg (fun z => 2 ≤ outgoing (layAdd (fanLayout x f) (layout b)) z) eq).mp bigger.2
end
private lemma incidence_length (v : V) (l : List (V × V)) (ne : ∀ e ∈ l, e.1 ≠ e.2) :
    ((l.map unord).filter (fun z => decide (v ∈ z))).length =
      (l.map Prod.fst).count v + (l.map Prod.snd).count v := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have h := ne e List.mem_cons_self
    have tail := ih (fun i m => ne i (List.mem_cons_of_mem _ m))
    obtain ⟨a, b⟩ := e; change a ≠ b at h
    have z : v ∈ unord (a, b) ↔ a = v ∨ b = v := by simp [unord, Sym2.mem_iff, eq_comm]
    simp only [List.map_cons, List.filter_cons, List.count_cons]
    by_cases va : a = v
    · subst a; have vb := Ne.symm h; simp [z, vb, beq_iff_eq, tail]; omega
    · by_cases vb : b = v
      · subst b; simp [z, va, beq_iff_eq, tail]; omega
      · simp [z, va, vb, beq_iff_eq, tail]
private lemma tree_degree [Fintype V] (h : Presentation V) (ok : h.Valid) (v :
    V) [DecidableRel h.tree.Adj] :
    h.tree.degree v = (h.stems.map Prod.fst).count v + (h.stems.map Prod.snd).count v := by
  have ed := tree_edges h ok
  rw [← h.tree.card_incidenceFinset_eq_degree, h.tree.incidenceFinset_eq_filter, ed.1]
  have eq : (h.stems.map unord).toFinset.filter (fun e => v ∈ e) =
    ((h.stems.map unord).filter (fun e => decide (v ∈ e))).toFinset := by
    ext e; simp
  rw [eq, List.toFinset_card_of_nodup (ed.2.filter _)]
  exact incidence_length v h.stems (stem_ne h ok)

omit [DecidableEq V] in
/-- **The rim has precisely the tree leaves.** The marked vertex and the fan's
contour leaves have tree degree one; every other vertex has tree degree at least
three. This verifies the degree hypothesis for arbitrary arity, rather than imposing
cubicity or supplying an independent leaf set.

Source: Eppstein, [§1, p. 1](https://arxiv.org/pdf/1502.05334v2#page=1), spanning tree without degree-two vertices and outer leaf cycle. -/
public theorem leaf_degrees [Fintype V] (h : Presentation V) (ok : h.Valid) (v :
    V) [DecidableRel h.tree.Adj] :
    (v ∈ h.rim ↔ h.tree.degree v = 1) ∧ (v ∉ h.rim → 3 ≤ h.tree.degree v) := by
  classical
  let A := fanLayout h.top h.fan
  have c : Census (fanLayout h.top h.fan) := (fan_census h.top h.fan).1
  have rt := (fan_sound h.top h.fan).1
  have d := tree_degree h ok v
  change h.tree.degree v = (h.mark :: A.stems.map Prod.fst).count v +
    (h.top :: A.stems.map Prod.snd).count v at d
  have inc : (h.top :: A.stems.map Prod.snd).Perm A.vertices := rt ▸ c.1.cons A.root
  rw [inc.count_eq] at d
  have nd : A.vertices.Nodup := ok.1.of_cons; have out := ok.1.notMem
  have leaves : A.leaves.Sublist A.vertices := (fan_actual h.top h.fan).1.1
  have choice : ((A.stems.map Prod.fst).count v = 0 ∧ A.leaves.count v = A.vertices.count v) ∨
      (2 ≤ (A.stems.map Prod.fst).count v ∧ A.leaves.count v < A.vertices.count v) := c.2 v
  have rim : v ∈ h.rim ↔ v = h.mark ∨ v ∈ A.leaves := by simp [Presentation.rim, A, or_comm]
  by_cases eq : v = h.mark
  · subst v; have none : A.vertices.count h.mark = 0 := List.count_eq_zero.mpr out
    have z : (A.stems.map Prod.fst).count h.mark = 0 :=
      (choice.resolve_right (by rw [none]; omega)).1
    rw [rim]; simp [none, z] at d; simp [d]
  · have vm : v ∈ A.vertices := (List.mem_cons.mp (ok.2 v)).resolve_left eq
    have once := List.count_eq_one_of_mem nd vm
    simp only [List.count_cons, beq_iff_eq, Ne.symm eq, ite_false, Nat.add_zero, once] at d
    rw [once] at choice; rw [rim, or_iff_right eq]
    rcases choice with ⟨z, one⟩ | ⟨big, zero⟩
    · have m := List.count_pos_iff.mp (show 0 < A.leaves.count v by omega)
      have deg : h.tree.degree v = 1 := by omega
      simp [m, deg]
    · have no : v ∉ A.leaves := by intro m; have := List.count_pos_iff.mpr m; omega
      have deg : 3 ≤ h.tree.degree v := by omega
      simp [no]; omega
end Degrees


/-- **Unused neighbor at the marked leaf.** A mode specifies the actual tree or
rim edge to avoid, not only a variant of the order in which a list is traversed.

Source: Eppstein, [Thm. 4, Fig. 3, pp. 6–7](https://arxiv.org/pdf/1502.05334v2#page=6); this marked-leaf conclusion follows from the three routes. -/
@[expose] public def Presentation.unused (h : Presentation V) (m : Omit) :=
  let A := fanLayout h.top h.fan
  match m with | .stem => A.root | .first => A.lo | .last => A.hi
private lemma distinct_ports (h : Presentation V) (ok : h.Valid) :
    let A := fanLayout h.top h.fan; A.root ≠ A.lo ∧ A.root ≠ A.hi ∧ A.lo ≠ A.hi := by
  let A := fanLayout h.top h.fan
  have f := fan_actual h.top h.fan; have en := (fan_sound h.top h.fan).2.1
  have nd : A.vertices.Nodup := ok.1.of_cons
  have root : A.root ∉ A.leaves := fun m => nd.notMem (f.2.1.subset m)
  refine ⟨fun eq => root (eq ▸ (end_mem en).1), fun eq => root (eq ▸ (end_mem en).2), ?_⟩
  intro eq
  have ne : A.leaves ≠ [] := fun e => by have len : 2 ≤ A.leaves.length := f.2.2; simp [e] at len
  have a : A.leaves.head ne = A.lo := Option.some.inj ((List.head?_eq_some_head ne).symm.trans en.1)
  have b : A.leaves.getLast ne = A.hi := Option.some.inj
    ((List.getLast?_eq_some_getLast ne).symm.trans en.2)
  obtain ⟨v, e⟩ := (List.Nodup.head_eq_getLast_iff ne (nd.sublist f.1.1)).mp (a.trans
    (eq.trans b.symm))
  have len : 2 ≤ A.leaves.length := f.2.2; simp [e] at len
private lemma leave_out {G : SimpleGraph V} {v a b c : V} {l : List V} (en : Ends l a b) (chain :
    l.IsChain G.Adj) (vo : v ∉ l) (va : G.Adj v a) (bv : G.Adj b v) (ac : a ≠ c) (bc : b ≠ c) :
    (v :: (l ++ [v])).IsChain (G.deleteEdges {s(v, c)}).Adj := by
  let H := G.deleteEdges {s(v, c)}
  have mid : l.IsChain H.Adj := chain.imp_of_mem_imp (by
    intro x y xm ym e
    apply deleteEdges_adj.mpr
    refine ⟨e, ?_⟩
    intro m; rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp m) with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact vo xm
    · exact vo ym)
  have first : H.Adj v a := deleteEdges_adj.mpr ⟨va, fun m => (Sym2.eq_iff.mp
    (Set.mem_singleton_iff.mp m)).elim (fun h => ac h.2) (fun h => va.ne h.2.symm)⟩
  have last : H.Adj b v := deleteEdges_adj.mpr ⟨bv, fun m => (Sym2.eq_iff.mp
    (Set.mem_singleton_iff.mp m)).elim (fun h => bv.ne h.1) (fun h => bc h.1)⟩
  have path : Route H a b l l := ⟨en, mid, .refl _⟩
  exact (concatR (concatR (atom H v) path first) (atom H v) last).2.1

/-- **Survival of each single boundary-edge deletion.** The computed tour is a
Hamiltonian cycle even after deleting the specified edge incident to the marked leaf.
This covers all three pairs of boundary edges without a claim about simultaneous
failures or about deleting arbitrary edges far from the mark.

Source: Eppstein, [Thm. 4 and Fig. 3, pp. 6–7](https://arxiv.org/pdf/1502.05334v2#page=6); the marked-leaf strengthening is derived here. -/
public theorem deletion_hamiltonian [Fintype V] [DecidableEq V] (h : Presentation V) (ok :
    h.Valid) (m : Omit) :
    (h.graph.deleteEdges {s(h.mark, h.unused m)}).IsHamiltonian := by
  have cert := tour_spec h ok m; have p := ports h ok m
  have vo : h.mark ∉ h.path m := fun vm => ok.1.notMem (p.1.2.2.mem_iff.mp vm)
  let l := h.tour m; have ne : l ≠ [] := List.cons_ne_nil _ _
  apply IsHamiltonian.of_cyclic_list _ l ne _ _ (cert.2.2.2.1.nodup_iff.mpr ok.1)
    (fun v => cert.2.2.2.1.mem_iff.mpr (ok.2 v)) cert.2.2.2.2
  · have a := cert.2.1
    have b := cert.2.2.1
    rw [List.head?_eq_some_head ne] at a
    rw [List.getLast?_eq_some_getLast ne] at b
    exact (Option.some.inj a).trans (Option.some.inj b).symm
  · apply leave_out p.1.1 p.1.2.1 vo p.2.1 p.2.2 <;> have d := distinct_ports h ok
    · cases m with | stem => exact d.1.symm | first => exact d.1 | last => exact d.2.1
    · cases m with | stem => exact d.2.1.symm | first => exact d.2.2.symm | last => exact d.2.2

/-- **Checked tour constructor.** Return the computed tour if the supplied labels
are distinct and cover the finite vertex type. Invalid labelings are rejected, not
silently relabeled or treated as smaller examples.

Source: Eppstein, [§1 and Thm. 4, pp. 1, 6–7](https://arxiv.org/pdf/1502.05334v2#page=6); input validation is derived here. -/
@[expose] public def Presentation.tour? [Fintype V] [DecidableEq V] (h : Presentation V) (m :
    Omit) : Option (List V) :=
  if _ : h.vertices.Nodup ∧ ∀ v : V, v ∈ h.vertices then some (h.tour m) else none

/-- **Acceptance exactly characterizes valid presentations.** The checked routine
returns the specified boundary tour on precisely the valid labelings. Its successful
result therefore has the spanning and adjacency guarantees above.

Source: Eppstein, [§1 and Thm. 4, pp. 1, 6–7](https://arxiv.org/pdf/1502.05334v2#page=6); the certificate specification is derived here. -/
public theorem tour?_iff [Fintype V] [DecidableEq V] {h : Presentation V} {m : Omit} {l :
    List V} : h.tour? m = some l ↔ h.Valid ∧ h.tour m = l := by
  unfold Presentation.tour? Presentation.Valid; split <;> simp_all

end SimpleGraph.Halin
