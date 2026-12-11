/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Data.Fintype.Sum

/-!
# Nearest-neighbor interchange and expansion of a vertex into a clique

In a simple graph, an interchange replaces the outside edges of a three-edge path by the two
crossed edges. Expanding a vertex gives each of its neighbors a separate attachment on a clique.
At a cubic vertex this is triangle expansion; using the neighbors themselves as tip indices
makes the construction independent of any ordering of the three incident edges.
-/

@[expose] public section

namespace SimpleGraph

/-- Simple graphs `G` and `H` on the same vertices differ by a nearest-neighbor interchange
if a path `a-b-c-d` of four distinct vertices in `G` becomes `a-c-b-d` in `H`. The two
inserted edges must be absent in `G`, the two deleted edges absent in `H`, and the remaining
edge sets must agree. The edge `a-d`, if present, need not be absent.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §1, Figure 1(ii). -/
def IsNNI {V : Type*} (G H : SimpleGraph V) : Prop :=
  ∃ a b c d : V, a ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
    ¬ G.Adj a c ∧ ¬ G.Adj b d ∧ H.Adj a c ∧ H.Adj c b ∧ H.Adj b d ∧
    ¬ H.Adj a b ∧ ¬ H.Adj c d ∧ G.edgeSet \ {s(a, b), s(c, d)} = H.edgeSet \ {s(a, c), s(b, d)}

/-- If a nearest-neighbor interchange takes `G` to `H`, another takes `H` back to `G`.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §1. -/
theorem IsNNI.symm {V : Type*} {G H : SimpleGraph V} (h : G.IsNNI H) : H.IsNNI G := by
  obtain ⟨a, b, c, d, had, hab, hbc, hcd, hac, hbd, kac, kcb, kbd, kab, kcd, he⟩ := h
  exact ⟨a, c, b, d, had, kac, kcb, kbd, kab, kcd, hab, hbc, hcd, hac, hbd, he.symm⟩

/-- Expanding `v` into a clique keeps the induced graph off `v`. The new tips, one per neighbor
of `v`, are adjacent pairwise and each attaches to its own old neighbor and no other old vertex.
For three neighbors the clique is a triangle.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, Figure 3 (three neighbors); the clique
version is the same construction for arbitrary degree. -/
def expandToClique {V : Type*} (G : SimpleGraph V) (v : V) :
    SimpleGraph ({x : V // x ≠ v} ⊕ G.neighborSet v) where
  Adj
    | .inl x, .inl y => G.Adj x.val y.val
    | .inl x, .inr j => x.val = j.val
    | .inr i, .inl y => i.val = y.val
    | .inr i, .inr j => i ≠ j
  symm := ⟨by rintro (x | i) (y | j) h <;> exact h.symm⟩
  loopless := ⟨by rintro (x | i); exacts [G.loopless.irrefl _, not_not_intro rfl]⟩

/-- In a simple graph, expanding `v` into a clique gives a bijection of neighbor sets at each
old vertex `x ≠ v`. Its edge to `v`, if any, now ends at the tip indexed by `x`.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, Figure 3; derived here for any degree. -/
noncomputable def neighborEquiv_expandToClique_inl {V : Type*}
    (G : SimpleGraph V) (v : V) (x : {z // z ≠ v}) :
    (G.expandToClique v).neighborSet (.inl x) ≃ G.neighborSet x.val := by
  let f : ((G.expandToClique v).neighborSet (.inl x)) → G.neighborSet x.val := fun w =>
    match w with
    | ⟨.inl y, h⟩ => ⟨y.val, h⟩
    | ⟨.inr j, h⟩ => ⟨v, by
        rw [show x.val = j.val from h]
        exact G.adj_symm j.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨y | i, hy⟩ ⟨z | j, hz⟩ he
    all_goals apply Subtype.ext; have hv := congrArg Subtype.val he
    · exact congrArg Sum.inl (Subtype.ext hv)
    · exact (y.property hv).elim
    · exact (z.property hv.symm).elim
    · exact congrArg Sum.inr (Subtype.ext ((show x.val = i.val from hy).symm.trans hz))
  · rintro ⟨y, hy⟩
    by_cases h : y = v
    · subst y
      exact ⟨⟨.inr ⟨x.val, hy.symm⟩, rfl⟩, rfl⟩
    · exact ⟨⟨.inl ⟨y, h⟩, hy⟩, rfl⟩

/-- In a simple graph, expanding `v` into a clique preserves the number of neighbors of each
old vertex `x ≠ v`. Its edge to `v`, if any, now ends at the tip indexed by `x`.
On infinite neighbor sets `Nat.card` is zero on both sides.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, Figure 3; derived here for any degree. -/
theorem card_neighborSet_expandToClique_inl {V : Type*}
    (G : SimpleGraph V) (v : V) (x : {z // z ≠ v}) :
    Nat.card ((G.expandToClique v).neighborSet (.inl x)) = Nat.card (G.neighborSet x.val) :=
  Nat.card_congr (G.neighborEquiv_expandToClique_inl v x)

/-- Each tip of the clique replacing `v` has a neighbor set in bijection with the neighbors of `v`:
one old vertex and all tips except itself.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, Figure 3; derived here for any degree. -/
noncomputable def neighborEquiv_expandToClique_inr {V : Type*}
    (G : SimpleGraph V) (v : V) (i : G.neighborSet v) :
    (G.expandToClique v).neighborSet (.inr i) ≃ G.neighborSet v := by
  let f : ((G.expandToClique v).neighborSet (.inr i)) → G.neighborSet v := fun w =>
    match w.val with
    | .inl _ => i
    | .inr j => j
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨x | j, hx⟩ ⟨y | k, hy⟩ h
    all_goals apply Subtype.ext
    · exact congrArg Sum.inl (Subtype.ext ((show i.val = x.val from hx).symm.trans hy))
    · exact ((show i ≠ k from hy) h).elim
    · exact ((show i ≠ j from hx) h.symm).elim
    · exact congrArg Sum.inr h
  · intro j
    by_cases h : i = j
    · subst j
      exact ⟨⟨.inl ⟨i.val, i.property.ne.symm⟩, rfl⟩, rfl⟩
    · exact ⟨⟨.inr j, h⟩, rfl⟩

/-- Each tip of the clique replacing `v` has as many neighbors as `v` had: one old vertex and
all tips except itself.
On infinite neighbor sets `Nat.card` is zero on both sides.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, Figure 3; derived here for any degree. -/
theorem card_neighborSet_expandToClique_inr {V : Type*}
    (G : SimpleGraph V) (v : V) (i : G.neighborSet v) :
    Nat.card ((G.expandToClique v).neighborSet (.inr i)) = Nat.card (G.neighborSet v) :=
  Nat.card_congr (G.neighborEquiv_expandToClique_inr v i)

/-- Expanding a vertex with at least one neighbor into a clique preserves connectedness of a
connected simple graph.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, Figure 3; derived here for any positive degree. -/
theorem Connected.expandToClique {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (v : V)
    (hne : (G.neighborSet v).Nonempty) : (G.expandToClique v).Connected := by
  classical
  obtain ⟨i, hi⟩ := hne
  let t : G.neighborSet v := ⟨i, hi⟩
  let K := G.expandToClique v
  let f (x : V) : {z : V // z ≠ v} ⊕ G.neighborSet v :=
    if h : x = v then .inr t else .inl ⟨x, h⟩
  have tips (j k : G.neighborSet v) : K.Reachable (.inr j) (.inr k) := by
    by_cases h : j = k
    · subst k; exact .rfl
    · exact (show K.Adj (.inr j) (.inr k) from h).reachable
  have adj {a b : V} (h : G.Adj a b) : K.Reachable (f a) (f b) := by
    by_cases ha : a = v
    · subst a
      simp only [f, dite_eq_left rfl, dite_eq_right h.ne.symm]
      exact (tips t ⟨b, h⟩).trans
        (show K.Adj (.inr ⟨b, h⟩) (.inl ⟨b, h.ne.symm⟩) from rfl).reachable
    by_cases hb : b = v
    · subst b
      simp only [f, dite_eq_left rfl, dite_eq_right ha]
      exact (show K.Adj (.inl ⟨a, ha⟩) (.inr ⟨a, h.symm⟩) from rfl).reachable.trans (tips _ t)
    · simpa only [f, dite_eq_right ha, dite_eq_right hb] using
        (show K.Adj (.inl ⟨a, ha⟩) (.inl ⟨b, hb⟩) from h).reachable
  have old (a b : V) : K.Reachable (f a) (f b) := by
    have path := (G.reachable_iff_reflTransGen a b).mp (hG a b)
    induction path with
    | refl => exact .rfl
    | tail _ h ih => exact ih.trans (adj h)
  have covers (x : {z : V // z ≠ v} ⊕ G.neighborSet v) : ∃ a, K.Reachable x (f a) := by
    cases x with
    | inl a => exact ⟨a.val, by simp only [f, dite_eq_right a.property]; exact .rfl⟩
    | inr j => exact ⟨v, by simpa only [f, dite_eq_left rfl] using tips j t⟩
  let : Nonempty ({z : V // z ≠ v} ⊕ G.neighborSet v) := ⟨.inr t⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, ha⟩ := covers x
  obtain ⟨b, hb⟩ := covers y
  exact ha.trans ((old a b).trans hb.symm)

/-- On a simple graph in which every pair of vertices is reachable, the shortest walk length,
cast to the reals, defines a metric. The minimum is attained, even without assuming the graph
finite. This applies to the operation graphs of networks and their individual tiers.

Sources: Huber, Moulton and Wu, arXiv:1601.01788, §5, Theorem 5 (shortest-path metric). -/
theorem exists_shortestWalkMetric {V : Type*} (G : SimpleGraph V) (h : G.Preconnected) :
    ∃ m : MetricSpace V, ∀ a b, m.dist a b = (G.dist a b : ℝ) ∧
      IsLeast {n : ℕ | ∃ p : G.Walk a b, p.length = n} (G.dist a b) := by
  let m : MetricSpace V := {
    dist := fun a b => (G.dist a b : ℝ)
    dist_self := fun a => by simp
    dist_comm := fun a b => by rw [G.dist_comm]
    dist_triangle := fun a b c => by exact_mod_cast (h a b).dist_triangle_left c
    eq_of_dist_eq_zero := fun {a b} hab => (h a b).dist_eq_zero_iff.mp (by exact_mod_cast hab) }
  refine ⟨m, fun a b => ⟨rfl, (h a b).exists_walk_length_eq_dist, ?_⟩⟩
  rintro _ ⟨p, rfl⟩
  exact G.dist_le p

end SimpleGraph
