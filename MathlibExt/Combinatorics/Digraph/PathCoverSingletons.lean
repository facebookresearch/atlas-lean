/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.PathCover
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Minimum path covers with the most single-vertex paths

Let `D` be a finite digraph with `n` vertices that is acyclic and transitive
(`IsTransitiveDAG`). Its bipartite graph `B^ε`, `Digraph.doubleCoverWithSelfEdges`, has a left
copy `x_l` and a right copy `x_r` of every vertex `x`, an edge `x_l y_r` of weight `1` for every
arc `x → y` of `D`, and an edge `x_l x_r` of weight `1 / (n + 1)` for every vertex `x`
(`Digraph.matchingWeight`). Contracting each pair `x_l, x_r` turns a matching of `B^ε` into a
graph on the vertices of `D`; `Digraph.contractedComponents` is the family of its connected
components.

O'Neil and Emrich prove that for a maximum-weight matching these components form a minimum path
cover of `D` that has, among minimum path covers, the most paths with a single vertex. Together
the `n` light edges `x_l x_r` weigh less than one arc edge, so the arc edges of a maximum-weight
matching form a maximum matching of the bipartite graph of arc edges, before the edges `x_l x_r`
are inserted. The number of components is then `n` minus the size of that matching, the fewest
paths a path cover can have, and the light edges isolate as many vertices as possible among such
covers.

## Main definitions

* `Digraph.doubleCoverWithSelfEdges`: the bipartite graph `B^ε`.
* `Digraph.matchingWeight`: the total weight of a matching of `B^ε`.
* `Digraph.contractedComponents`: the connected components left by a matching once the two copies
  of each vertex are contracted.

## Main results

* `Digraph.minPathCover_of_maxWeightMatching`: for a finite transitive DAG `D` and a
  maximum-weight matching of `B^ε`, the contracted components form a path cover of `D` with
  `minPathCoverSize D` paths, and no path cover with `minPathCoverSize D` paths has more
  single-vertex paths.

## References

* S. T. O'Neil and S. J. Emrich, *Haplotype and minimum-chimerism consensus determination using
  short sequence data*, BMC Genomics 13 (Suppl 2) (2012), S4, Methods, "Minimum coloring",
  Theorem 1.
-/

@[expose] public section

namespace Digraph

open MathlibExt.Combinatorics.Digraph.PathCoverWanted

variable {V : Type*}

/-- **Bipartite graph with light self-edges.** For a digraph $D$ on $V$, the graph $B^\varepsilon$
on $V \oplus V$ has a left copy $x_l$ (`Sum.inl x`) and a right copy $x_r$ (`Sum.inr x`) of every
vertex $x$, and joins $x_l$ to $y_r$ when $D$ has an arc $x \to y$ or $x = y$ (O'Neil and Emrich,
*BMC Genomics* 13 (Suppl 2) (2012) S4, Methods, "Minimum coloring"). It therefore has the edge
$x_l x_r$ for every vertex $x$, and a loop $x \to x$ of $D$ adds no other edge. For finite $V$
with $n$ elements, `Digraph.matchingWeight` gives weight $1$ to the edges $x_l y_r$ with $x \ne y$
and weight $1 / (n + 1)$ to the edges $x_l x_r$. -/
def doubleCoverWithSelfEdges (D : Digraph V) : SimpleGraph (V ⊕ V) where
  Adj
    | .inl u, .inr v => D.Adj u v ∨ u = v
    | .inr v, .inl u => D.Adj u v ∨ u = v
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x => by cases x <;> exact not_false⟩

open Classical in
/-- **Weight of a matching of $B^\varepsilon$.** For a digraph $D$ on a finite set $V$ of $n$
vertices, the weight of a subgraph $M$ of $B^\varepsilon$ (`Digraph.doubleCoverWithSelfEdges`) is
the sum over its edges $x_l y_r$ of $1$ when $x \ne y$ and of $1 / (n + 1)$ when $x = y$ (O'Neil
and Emrich, *BMC Genomics* 13 (Suppl 2) (2012) S4, Methods, "Minimum coloring"). -/
noncomputable def matchingWeight [Fintype V] {D : Digraph V}
    (M : D.doubleCoverWithSelfEdges.Subgraph) : ℚ :=
  ∑ p ∈ Finset.univ.filter (fun p : V × V => M.Adj (.inl p.1) (.inr p.2)),
    if p.1 = p.2 then 1 / (Fintype.card V + 1 : ℚ) else 1

open Classical in
/-- **Components of a contracted matching.** For a digraph $D$ on a finite set $V$ and a subgraph
$M$ of $B^\varepsilon$ (`Digraph.doubleCoverWithSelfEdges`), contracting the two copies $x_l$ and
$x_r$ of each vertex $x$ gives the graph on $V$ that joins $x \ne y$ when $M$ has the edge
$x_l y_r$ or the edge $y_l x_r$, and `Digraph.contractedComponents M` is the family of the vertex
sets of the connected components of that graph (O'Neil and Emrich, *BMC Genomics* 13 (Suppl 2)
(2012) S4, Methods, "Minimum coloring", Theorem 1). -/
noncomputable def contractedComponents [Fintype V] {D : Digraph V}
    (M : D.doubleCoverWithSelfEdges.Subgraph) : Finset (Finset V) :=
  Finset.univ.image fun x =>
    Finset.univ.filter ((SimpleGraph.fromRel fun u v => M.Adj (.inl u) (.inr v)).Reachable x)

section Proofs

variable {D : Digraph V}

/-! ### Matchings of `B^ε` as sets of pairs -/

private theorem adj_of_matchingAdj {M : D.doubleCoverWithSelfEdges.Subgraph} {u v : V}
    (h : M.Adj (.inl u) (.inr v)) : D.Adj u v ∨ u = v :=
  M.adj_sub h

private theorem eq_of_matchingAdj_left {M : D.doubleCoverWithSelfEdges.Subgraph}
    (hM : M.IsMatching) {u v w : V} (hv : M.Adj (.inl u) (.inr v))
    (hw : M.Adj (.inl u) (.inr w)) : v = w :=
  Sum.inr_injective (hM.eq_of_adj_left hv hw)

private theorem eq_of_matchingAdj_right {M : D.doubleCoverWithSelfEdges.Subgraph}
    (hM : M.IsMatching) {u v w : V} (hu : M.Adj (.inl u) (.inr w))
    (hv : M.Adj (.inl v) (.inr w)) : u = v :=
  Sum.inl_injective (hM.eq_of_adj_right hu hv)

/-- The subgraph of `B^ε` whose edges are the `x_l y_r` with `(x, y) ∈ F`. -/
private def ofPairs (F : Finset (V × V)) (hF : ∀ p ∈ F, D.Adj p.1 p.2 ∨ p.1 = p.2) :
    D.doubleCoverWithSelfEdges.Subgraph where
  verts := {a | ∃ p ∈ F, a = .inl p.1 ∨ a = .inr p.2}
  Adj a b := ∃ p ∈ F, (a = .inl p.1 ∧ b = .inr p.2) ∨ (a = .inr p.2 ∧ b = .inl p.1)
  adj_sub := by
    rintro a b ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact hF p hp
  edge_vert := by
    rintro a b ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨p, hp, Or.inl rfl⟩
    · exact ⟨p, hp, Or.inr rfl⟩
  symm := ⟨fun a b ⟨p, hp, h⟩ => ⟨p, hp, h.symm.imp And.symm And.symm⟩⟩

private theorem ofPairs_adj {F : Finset (V × V)} {hF : ∀ p ∈ F, D.Adj p.1 p.2 ∨ p.1 = p.2}
    {u v : V} : (ofPairs F hF).Adj (.inl u) (.inr v) ↔ (u, v) ∈ F := by
  constructor
  · rintro ⟨p, hp, ⟨h₁, h₂⟩ | ⟨h₁, -⟩⟩
    · cases h₁; cases h₂; exact hp
    · cases h₁
  · intro h
    exact ⟨(u, v), h, Or.inl ⟨rfl, rfl⟩⟩

private theorem isMatching_ofPairs {F : Finset (V × V)}
    {hF : ∀ p ∈ F, D.Adj p.1 p.2 ∨ p.1 = p.2}
    (h₁ : ∀ p ∈ F, ∀ q ∈ F, p.1 = q.1 → p = q) (h₂ : ∀ p ∈ F, ∀ q ∈ F, p.2 = q.2 → p = q) :
    (ofPairs F hF).IsMatching := by
  rintro a ⟨p, hp, rfl | rfl⟩
  · refine ⟨.inr p.2, ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    rintro b ⟨q, hq, ⟨hpq, rfl⟩ | ⟨hpq, -⟩⟩
    · rw [h₁ p hp q hq (Sum.inl_injective hpq)]
    · cases hpq
  · refine ⟨.inl p.1, ⟨p, hp, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
    rintro b ⟨q, hq, ⟨hpq, -⟩ | ⟨hpq, rfl⟩⟩
    · cases hpq
    · rw [h₂ p hp q hq (Sum.inr_injective hpq)]

open Classical in
private theorem matchingWeight_ofPairs [Fintype V] (F : Finset (V × V))
    (hF : ∀ p ∈ F, D.Adj p.1 p.2 ∨ p.1 = p.2) :
    matchingWeight (ofPairs F hF) =
      ∑ p ∈ F, if p.1 = p.2 then 1 / (Fintype.card V + 1 : ℚ) else 1 := by
  unfold matchingWeight
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp [ofPairs_adj]

open Classical in
/-- The weight of a subgraph of `B^ε` is the number of its edges `x_l y_r` with `x ≠ y` plus
`1 / (n + 1)` times the number of its edges `x_l x_r`. -/
private theorem matchingWeight_eq [Fintype V] (M : D.doubleCoverWithSelfEdges.Subgraph) :
    matchingWeight M =
      ((Finset.univ.filter fun p : V × V => M.Adj (.inl p.1) (.inr p.2) ∧ p.1 ≠ p.2).card : ℚ) +
        (Finset.univ.filter fun x : V => M.Adj (.inl x) (.inr x)).card *
          (1 / (Fintype.card V + 1 : ℚ)) := by
  unfold matchingWeight
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
    add_comm, Finset.filter_filter, Finset.filter_filter]
  have hdiag : (Finset.univ.filter fun p : V × V =>
      M.Adj (.inl p.1) (.inr p.2) ∧ p.1 = p.2).card =
      (Finset.univ.filter fun x : V => M.Adj (.inl x) (.inr x)).card := by
    refine Finset.card_nbij' Prod.fst (fun x => (x, x)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
      obtain ⟨-, h, he⟩ := hp
      rw [← he] at h
      exact ⟨Finset.mem_univ _, h⟩
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, hx.2, rfl⟩
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      exact Prod.ext rfl hp.2.2
    · intro x _
      rfl
  rw [hdiag]

/-! ### Ranks in a transitive DAG -/

open Classical in
/-- The number of vertices with an arc into `v`. -/
private noncomputable def rank [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  (Finset.univ.filter fun u => D.Adj u v).card

private theorem rank_lt [Fintype V] (hD : IsTransitiveDAG D) {u v : V} (h : D.Adj u v) :
    rank D u < rank D v := by
  classical
  unfold rank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨u, by simpa using h, by simpa using hD.irrefl u⟩
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hD.trans w u v hw h

/-! ### Components of a contracted matching -/

/-- The heavy edges of a subgraph of `B^ε`, its edges `x_l y_r` with `x ≠ y`, as a relation on
`V`. -/
private def heavy (M : D.doubleCoverWithSelfEdges.Subgraph) (u v : V) : Prop :=
  M.Adj (.inl u) (.inr v) ∧ u ≠ v

private theorem fromRel_adj_iff {M : D.doubleCoverWithSelfEdges.Subgraph} {u v : V} :
    (SimpleGraph.fromRel fun u v => M.Adj (.inl u) (.inr v)).Adj u v ↔
      heavy M u v ∨ heavy M v u := by
  rw [SimpleGraph.fromRel_adj]
  unfold heavy
  constructor
  · rintro ⟨hne, h | h⟩
    · exact Or.inl ⟨h, hne⟩
    · exact Or.inr ⟨h, hne.symm⟩
  · rintro (⟨h, hne⟩ | ⟨h, hne⟩)
    · exact ⟨hne, Or.inl h⟩
    · exact ⟨hne.symm, Or.inr h⟩

/-- Two vertices of one component are joined by a chain of heavy edges, in one direction. -/
private theorem reflTransGen_of_reachable {M : D.doubleCoverWithSelfEdges.Subgraph}
    (hM : M.IsMatching) {u w : V}
    (h : (SimpleGraph.fromRel fun u v => M.Adj (.inl u) (.inr v)).Reachable u w) :
    Relation.ReflTransGen (heavy M) u w ∨ Relation.ReflTransGen (heavy M) w u := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail a b _ hab ih =>
    rcases fromRel_adj_iff.mp hab with hab | hba
    · rcases ih with ih | ih
      · exact Or.inl (ih.tail hab)
      · rcases ih.cases_head with rfl | ⟨c, hac, hcu⟩
        · exact Or.inl (Relation.ReflTransGen.single hab)
        · rw [eq_of_matchingAdj_left hM hab.1 hac.1]
          exact Or.inr hcu
    · rcases ih with ih | ih
      · rcases ih.cases_tail with rfl | ⟨c, huc, hca⟩
        · exact Or.inr (Relation.ReflTransGen.single hba)
        · rw [eq_of_matchingAdj_right hM hba.1 hca.1]
          exact Or.inl huc
      · exact Or.inr (ih.head hba)

private theorem eq_or_adj_of_reflTransGen (hD : IsTransitiveDAG D)
    {M : D.doubleCoverWithSelfEdges.Subgraph} {u w : V}
    (h : Relation.ReflTransGen (heavy M) u w) : u = w ∨ D.Adj u w := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail a b _ hab ih =>
    have hab' : D.Adj a b := (adj_of_matchingAdj hab.1).resolve_right hab.2
    rcases ih with rfl | hua
    · exact Or.inr hab'
    · exact Or.inr (hD.trans _ _ _ hua hab')

private theorem adj_or_adj_of_reachable (hD : IsTransitiveDAG D)
    {M : D.doubleCoverWithSelfEdges.Subgraph} (hM : M.IsMatching) {u w : V} (hne : u ≠ w)
    (h : (SimpleGraph.fromRel fun u v => M.Adj (.inl u) (.inr v)).Reachable u w) :
    D.Adj u w ∨ D.Adj w u := by
  rcases reflTransGen_of_reachable hM h with h | h
  · exact Or.inl ((eq_or_adj_of_reflTransGen hD h).resolve_left hne)
  · exact Or.inr ((eq_or_adj_of_reflTransGen hD h).resolve_left (Ne.symm hne))

open Classical in
private theorem mem_contractedComponents [Fintype V] {M : D.doubleCoverWithSelfEdges.Subgraph}
    {s : Finset V} :
    s ∈ contractedComponents M ↔ ∃ x, s = Finset.univ.filter
      ((SimpleGraph.fromRel fun u v => M.Adj (.inl u) (.inr v)).Reachable x) := by
  classical
  unfold contractedComponents
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, by congr⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, by congr⟩

private theorem isPathCover_contractedComponents [Fintype V] (hD : IsTransitiveDAG D)
    {M : D.doubleCoverWithSelfEdges.Subgraph} (hM : M.IsMatching) :
    IsPathCover D (contractedComponents M) := by
  classical
  set G := SimpleGraph.fromRel fun u v => M.Adj (.inl u) (.inr v)
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨x, rfl⟩ := mem_contractedComponents.mp hs
    have hx : x ∈ Finset.univ.filter (G.Reachable x) := by simp
    refine ⟨isPath_of_isChain D hD ⟨x, hx⟩ ?_, ⟨x, hx⟩⟩
    intro u hu w hw huw
    rw [Finset.mem_coe, Finset.mem_filter] at hu hw
    replace hu := hu.2
    replace hw := hw.2
    rcases adj_or_adj_of_reachable hD hM huw (hu.symm.trans hw) with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  · intro s hs t ht hst
    obtain ⟨x, rfl⟩ := mem_contractedComponents.mp hs
    obtain ⟨y, rfl⟩ := mem_contractedComponents.mp ht
    rw [Finset.disjoint_left]
    intro z hzx hzy
    apply hst
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzx hzy
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hzy.trans (hzx.symm.trans h), fun h => hzx.trans (hzy.symm.trans h)⟩
  · intro a
    refine ⟨Finset.univ.filter (G.Reachable a), mem_contractedComponents.mpr ⟨a, rfl⟩, ?_⟩
    simp

open Classical in
/-- In a transitive DAG, a matching with `k` heavy edges leaves at most `n - k` contracted
components. -/
private theorem card_contractedComponents_add_le [Fintype V] (hD : IsTransitiveDAG D)
    {M : D.doubleCoverWithSelfEdges.Subgraph} (hM : M.IsMatching) :
    (contractedComponents M).card +
        (Finset.univ.filter fun p : V × V => M.Adj (.inl p.1) (.inr p.2) ∧ p.1 ≠ p.2).card ≤
      Fintype.card V := by
  classical
  set G := SimpleGraph.fromRel fun u v => M.Adj (.inl u) (.inr v)
  set H := Finset.univ.filter fun p : V × V => M.Adj (.inl p.1) (.inr p.2) ∧ p.1 ≠ p.2
  set R := Finset.univ.filter fun v : V => ∀ u, ¬ heavy M u v
  -- every component contains a vertex with no incoming arc edge
  have hsub : contractedComponents M ⊆ R.image fun x => Finset.univ.filter (G.Reachable x) := by
    intro s hs
    obtain ⟨x, rfl⟩ := mem_contractedComponents.mp hs
    obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image (Finset.univ.filter (G.Reachable x))
      (rank D) ⟨x, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw hmin
    refine Finset.mem_image.mpr ⟨w, ?_, ?_⟩
    · simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      intro u hu
      have hux : G.Reachable x u :=
        hw.trans (SimpleGraph.Adj.reachable (fromRel_adj_iff.mpr (Or.inr hu)))
      have := hmin u hux
      have := rank_lt hD ((adj_of_matchingAdj hu.1).resolve_right hu.2)
      omega
    · ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hw.trans h, fun h => hw.symm.trans h⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  -- the vertices with an incoming arc edge are the heads of the arc edges
  have himage : H.image Prod.snd = Rᶜ := by
    ext v
    rw [Finset.mem_image, Finset.mem_compl, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, not_forall, not_not]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, (Finset.mem_filter.mp hp).2⟩
    · rintro ⟨u, hu⟩
      exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
  have hinj : H.card = (H.image Prod.snd).card := by
    refine (Finset.card_image_of_injOn ?_).symm
    intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_filter] at hp hq
    have hq' : M.Adj (.inl q.1) (.inr p.2) := hpq ▸ hq.2.1
    have h₁ : p.1 = q.1 := eq_of_matchingAdj_right hM hp.2.1 hq'
    exact Prod.ext h₁ hpq
  rw [hinj, himage, Finset.card_compl] at *
  have := Finset.card_le_univ R
  omega

open Classical in
/-- A vertex matched to its own copy is a component on its own. -/
private theorem contractedComponent_eq_singleton {M : D.doubleCoverWithSelfEdges.Subgraph}
    [Fintype V] (hM : M.IsMatching) {x : V} (hx : M.Adj (.inl x) (.inr x)) :
    Finset.univ.filter ((SimpleGraph.fromRel fun u v => M.Adj (.inl u) (.inr v)).Reachable x) =
      {x} := by
  classical
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    rcases h.cases_head with rfl | ⟨c, hxc, -⟩
    · rfl
    · exfalso
      rcases fromRel_adj_iff.mp hxc with h | h
      · exact h.2 (eq_of_matchingAdj_left hM hx h.1)
      · exact h.2 (eq_of_matchingAdj_right hM h.1 hx)
  · rintro rfl
    rfl

/-! ### The matching of a path cover -/

/-- A path cover with `c` paths, `s` of them single vertices, gives a matching of `B^ε` of weight
at least `n - c + s / (n + 1)`: the arcs from each vertex to the next vertex of its path, and the
self-edges of the single-vertex paths. -/
private theorem exists_matching_of_isPathCover [Fintype V] (hD : IsTransitiveDAG D)
    {P : Finset (Finset V)} (hP : IsPathCover D P) :
    ∃ M : D.doubleCoverWithSelfEdges.Subgraph, M.IsMatching ∧
      (Fintype.card V : ℚ) - P.card +
          (P.filter fun s => s.card = 1).card * (1 / (Fintype.card V + 1 : ℚ)) ≤
        matchingWeight M := by
  classical
  -- two vertices are in the same path
  set same : V → V → Prop := fun x y => ∃ s ∈ P, x ∈ s ∧ y ∈ s
  have hpart : ∀ s ∈ P, ∀ t ∈ P, ∀ x, x ∈ s → x ∈ t → s = t := by
    intro s hs t ht x hxs hxt
    by_contra hne
    exact Finset.disjoint_left.mp (hP.2.1 s hs t ht hne) hxs hxt
  have hsymm : ∀ {x y}, same x y → same y x := by
    rintro x y ⟨s, hs, hxs, hys⟩
    exact ⟨s, hs, hys, hxs⟩
  have hsame : ∀ {x y z}, same x y → same x z → same y z := by
    rintro x y z ⟨s, hs, hxs, hys⟩ ⟨t, ht, hxt, hzt⟩
    exact ⟨s, hs, hys, hpart t ht s hs x hxt hxs ▸ hzt⟩
  have hcomp : ∀ {x y}, same x y → x ≠ y → D.Adj x y ∨ D.Adj y x := by
    rintro x y ⟨s, hs, hxs, hys⟩ hne
    have hch := isChain_of_isPath D hD (hP.1 s hs).1
    rcases hch (Finset.mem_coe.mpr hxs) (Finset.mem_coe.mpr hys) hne with h | h
    · exact Or.inl (h.resolve_left hne)
    · exact Or.inr (h.resolve_left (Ne.symm hne))
  have hasymm : ∀ {x y}, D.Adj x y → D.Adj y x → False :=
    fun hxy hyx => hD.irrefl _ (hD.trans _ _ _ hxy hyx)
  -- a vertex of a single-vertex path is in no other path
  have hsingle : ∀ {x y}, {x} ∈ P → same x y → y = x := by
    rintro x y hx ⟨s, hs, hxs, hys⟩
    rw [hpart s hs {x} hx x hxs (Finset.mem_singleton_self x)] at hys
    exact Finset.mem_singleton.mp hys
  -- arcs to the next vertex of the path, and self-edges of single-vertex paths
  set F₁ := Finset.univ.filter fun p : V × V =>
    D.Adj p.1 p.2 ∧ same p.1 p.2 ∧ ∀ z, same p.1 z → D.Adj p.1 z → z = p.2 ∨ D.Adj p.2 z
  set F₂ := Finset.univ.filter fun p : V × V => p.1 = p.2 ∧ {p.1} ∈ P
  have hF₁ : ∀ {p}, p ∈ F₁ ↔
      D.Adj p.1 p.2 ∧ same p.1 p.2 ∧ ∀ z, same p.1 z → D.Adj p.1 z → z = p.2 ∨ D.Adj p.2 z := by
    intro p; simp [F₁]
  have hF₂ : ∀ {p}, p ∈ F₂ ↔ p.1 = p.2 ∧ {p.1} ∈ P := by
    intro p; simp [F₂]
  -- an arc of `F₁` never meets a single-vertex path
  have hF₁₂ : ∀ {x y}, D.Adj x y → same x y → {x} ∈ P ∨ {y} ∈ P → False := by
    rintro x y hxy hsxy (hx | hy)
    · rw [hsingle hx hsxy] at hxy
      exact hD.irrefl _ hxy
    · rw [hsingle hy (hsymm hsxy)] at hxy
      exact hD.irrefl _ hxy
  set F := F₁ ∪ F₂
  have hF : ∀ p ∈ F, D.Adj p.1 p.2 ∨ p.1 = p.2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact Or.inl (hF₁.mp hp).1
    · exact Or.inr (hF₂.mp hp).1
  have hfst : ∀ p ∈ F, ∀ q ∈ F, p.1 = q.1 → p = q := by
    rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq (rfl : x = x')
    rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
    · obtain ⟨hxy, hsxy, hy⟩ := hF₁.mp hp
      obtain ⟨hxy', hsxy', hy'⟩ := hF₁.mp hq
      rcases hy y' hsxy' hxy' with h | h
      · rw [h]
      · rcases hy' y hsxy hxy with h' | h'
        · rw [h']
        · exact (hasymm h h').elim
    · obtain ⟨hxy, hsxy, -⟩ := hF₁.mp hp
      exact (hF₁₂ hxy hsxy (Or.inl (hF₂.mp hq).2)).elim
    · obtain ⟨hxy', hsxy', -⟩ := hF₁.mp hq
      exact (hF₁₂ hxy' hsxy' (Or.inl (hF₂.mp hp).2)).elim
    · obtain ⟨h, -⟩ := hF₂.mp hp
      obtain ⟨h', -⟩ := hF₂.mp hq
      simp only at h h'
      rw [← h, ← h']
  have hsnd : ∀ p ∈ F, ∀ q ∈ F, p.2 = q.2 → p = q := by
    rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq (rfl : y = y')
    rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
    · obtain ⟨hxy, hsxy, hy⟩ := hF₁.mp hp
      obtain ⟨hxy', hsxy', hy'⟩ := hF₁.mp hq
      by_cases hxx : x = x'
      · rw [hxx]
      · have hsxx : same x x' := hsame (hsymm hsxy) (hsymm hsxy')
        exfalso
        rcases hcomp hsxx hxx with h | h
        · rcases hy x' hsxx h with h' | h'
          · rw [h'] at hxy'
            exact hD.irrefl _ hxy'
          · exact hasymm h' hxy'
        · rcases hy' x (hsymm hsxx) h with h' | h'
          · rw [h'] at hxy
            exact hD.irrefl _ hxy
          · exact hasymm h' hxy
    · obtain ⟨hxy, hsxy, -⟩ := hF₁.mp hp
      obtain ⟨h, hx⟩ := hF₂.mp hq
      simp only at h hx
      rw [h] at hx
      exact (hF₁₂ hxy hsxy (Or.inr hx)).elim
    · obtain ⟨hxy', hsxy', -⟩ := hF₁.mp hq
      obtain ⟨h, hx⟩ := hF₂.mp hp
      simp only at h hx
      rw [h] at hx
      exact (hF₁₂ hxy' hsxy' (Or.inr hx)).elim
    · obtain ⟨h, -⟩ := hF₂.mp hp
      obtain ⟨h', -⟩ := hF₂.mp hq
      simp only at h h'
      rw [h, h']
  refine ⟨ofPairs F hF, isMatching_ofPairs hfst hsnd, ?_⟩
  rw [matchingWeight_ofPairs, Finset.sum_union]
  swap
  · rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h := (hF₁.mp hp₁).1
    rw [(hF₂.mp hp₂).1] at h
    exact hD.irrefl _ h
  have hsum₁ : (∑ p ∈ F₁, if p.1 = p.2 then 1 / (Fintype.card V + 1 : ℚ) else 1) = F₁.card := by
    rw [Finset.sum_congr rfl fun p hp => ite_eq_right fun h => hD.irrefl p.2 (h ▸ (hF₁.mp hp).1)]
    simp
  have hsum₂ : (∑ p ∈ F₂, if p.1 = p.2 then 1 / (Fintype.card V + 1 : ℚ) else 1) =
      F₂.card * (1 / (Fintype.card V + 1 : ℚ)) := by
    rw [Finset.sum_congr rfl fun p hp => ite_eq_left (hF₂.mp hp).1]
    simp
  rw [hsum₁, hsum₂]
  -- the single-vertex paths are the self-edges
  have hcard₂ : F₂.card = (P.filter fun s => s.card = 1).card := by
    refine Finset.card_bij (fun p _ => ({p.1} : Finset V)) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨(hF₂.mp hp).2, Finset.card_singleton _⟩
    · intro p hp q hq hpq
      have h₁ : p.1 = q.1 := Finset.singleton_injective hpq
      exact Prod.ext h₁ (by rw [← (hF₂.mp hp).1, ← (hF₂.mp hq).1, h₁])
    · intro s hs
      obtain ⟨hsP, hs1⟩ := Finset.mem_filter.mp hs
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hs1
      exact ⟨(a, a), hF₂.mpr ⟨rfl, hsP⟩, rfl⟩
  -- every vertex but the last of its path starts an arc of `F₁`
  set L := Finset.univ.filter fun x : V => ∀ z, same x z → ¬ D.Adj x z
  have hL : L.card ≤ P.card := by
    have hex : ∀ x, ∃ s ∈ P, x ∈ s := hP.2.2
    choose f hfP hxf using hex
    refine Finset.card_le_card_of_injOn f (fun x _ => hfP x) ?_
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    replace hx := hx.2
    replace hy := hy.2
    by_contra hne
    have hsxy : same x y := ⟨f x, hfP x, hxf x, hxy ▸ hxf y⟩
    rcases hcomp hsxy hne with h | h
    · exact hx y hsxy h
    · exact hy x (hsymm hsxy) h
  have hLc : Lᶜ ⊆ F₁.image Prod.fst := by
    intro x hx
    simp only [L, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
      not_not] at hx
    obtain ⟨z₀, hz₀, hxz₀⟩ := hx
    obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun z => same x z ∧ D.Adj x z) (rank D) ⟨z₀, by simp [hz₀, hxz₀]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy hmin
    refine Finset.mem_image.mpr ⟨(x, y), hF₁.mpr ⟨hy.2, hy.1, fun z hz hxz => ?_⟩, rfl⟩
    by_cases hzy : z = y
    · exact Or.inl hzy
    · rcases hcomp (hsame hy.1 hz) (Ne.symm hzy) with h | h
      · exact Or.inr h
      · have := hmin z ⟨hz, hxz⟩
        have := rank_lt hD h
        omega
  have h₁ : Fintype.card V ≤ F₁.card + P.card := by
    have := (Finset.card_le_card hLc).trans Finset.card_image_le
    rw [Finset.card_compl] at this
    have := Finset.card_le_univ L
    omega
  rw [hcard₂]
  have h₁' : (Fintype.card V : ℚ) ≤ F₁.card + P.card := by exact_mod_cast h₁
  linarith

/-- **Minimum path cover with the most single-vertex paths.** Let $D$ be a finite digraph with
$n$ vertices that is acyclic and transitive, and let $M$ be a maximum-weight matching of the
bipartite graph $B^\varepsilon$ (`Digraph.doubleCoverWithSelfEdges`), whose edges $x_l y_r$ for
the arcs $x \to y$ of $D$ weigh $1$ and whose edges $x_l x_r$ weigh $1 / (n + 1)$
(`Digraph.matchingWeight`). Contract each pair $x_l, x_r$ and take the connected components
(`Digraph.contractedComponents`). The result is a minimum path cover of $D$, and among the
minimum path covers it has the most single-vertex paths (O'Neil and Emrich, *BMC Genomics* 13
(Suppl 2) (2012) S4, Methods, "Minimum coloring", Theorem 1). -/
theorem minPathCover_of_maxWeightMatching [Fintype V] (hD : IsTransitiveDAG D)
    {M : D.doubleCoverWithSelfEdges.Subgraph} (hM : M.IsMatching)
    (hmax : ∀ M' : D.doubleCoverWithSelfEdges.Subgraph, M'.IsMatching →
      matchingWeight M' ≤ matchingWeight M) :
    IsPathCover D (contractedComponents M) ∧
      (contractedComponents M).card = minPathCoverSize D ∧
      ∀ P, IsPathCover D P → P.card = minPathCoverSize D →
        (P.filter fun s => s.card = 1).card ≤
          ((contractedComponents M).filter fun s => s.card = 1).card := by
  classical
  set n := Fintype.card V
  set ε : ℚ := 1 / (n + 1)
  set H := Finset.univ.filter fun p : V × V => M.Adj (.inl p.1) (.inr p.2) ∧ p.1 ≠ p.2
  set S := Finset.univ.filter fun x : V => M.Adj (.inl x) (.inr x)
  set C := contractedComponents M
  have hC := isPathCover_contractedComponents hD hM
  have hCH : C.card + H.card ≤ n := card_contractedComponents_add_le hD hM
  have hw : matchingWeight M = H.card + S.card * ε := matchingWeight_eq M
  have hεpos : 0 < ε := by
    change (0 : ℚ) < 1 / (n + 1)
    positivity
  have hSε : (S.card : ℚ) * ε < 1 := by
    have hS : (S.card : ℚ) ≤ n := by exact_mod_cast Finset.card_le_univ S
    have hn : (0 : ℚ) < n + 1 := by positivity
    calc (S.card : ℚ) * ε = S.card / (n + 1) := by rw [mul_one_div]
      _ < 1 := by rw [div_lt_one hn]; linarith
  have hmC : minPathCoverSize D ≤ C.card := minPathCoverSize_le_card D hC
  obtain ⟨Q, hQ, hQcard⟩ := exists_isPathCover_card_eq_minPathCoverSize D
  obtain ⟨MQ, hMQ, hwQ⟩ := exists_matching_of_isPathCover hD hQ
  have hle := hmax MQ hMQ
  have hHm : n ≤ H.card + minPathCoverSize D := by
    have h0 : (0 : ℚ) ≤ (Q.filter fun s => s.card = 1).card * ε :=
      mul_nonneg (Nat.cast_nonneg _) hεpos.le
    rw [hQcard] at hwQ
    have : (n : ℚ) < H.card + minPathCoverSize D + 1 := by linarith
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have hCcard : C.card = minPathCoverSize D := by omega
  refine ⟨hC, hCcard, fun P hP hPcard => ?_⟩
  obtain ⟨MP, hMP, hwP⟩ := exists_matching_of_isPathCover hD hP
  have hle' := hmax MP hMP
  have hHn : (H.card : ℚ) + minPathCoverSize D = n := by exact_mod_cast (by omega)
  rw [hPcard] at hwP
  have hPS : ((P.filter fun s => s.card = 1).card : ℚ) * ε ≤ S.card * ε := by linarith
  have hPS' : (P.filter fun s => s.card = 1).card ≤ S.card := by
    exact_mod_cast le_of_mul_le_mul_right hPS hεpos
  refine hPS'.trans (Finset.card_le_card_of_injOn
    (fun x => Finset.univ.filter
      ((SimpleGraph.fromRel fun u v => M.Adj (.inl u) (.inr v)).Reachable x)) ?_ ?_)
  · intro x hx
    replace hx := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨mem_contractedComponents.mpr ⟨x, rfl⟩, ?_⟩
    simp only
    rw [contractedComponent_eq_singleton hM hx, Finset.card_singleton]
  · intro x hx y hy hxy
    replace hx := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    replace hy := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    simp only at hxy
    rw [contractedComponent_eq_singleton hM hx, contractedComponent_eq_singleton hM hy] at hxy
    exact Finset.singleton_injective hxy

end Proofs

end Digraph
