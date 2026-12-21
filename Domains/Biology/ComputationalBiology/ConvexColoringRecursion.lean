/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import Domains.Biology.ComputationalBiology.ConvexColorings
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Generating-function recursion for convex colorings of rooted trees

Let `T` be a finite rooted phylogenetic tree, whose internal vertices may have any out-degree at
least two, and `v` a vertex of `T`. Colorings of the leaves below `v` are counted up to renaming
of the colors through their extensions to the subtree at `v`. Let `f_k(v)` count the minimal
extensions with `k` colors in which `v` is a leaf or shares its color with at least two children,
`g_k(v)` the semiminimal extensions (restrictions of minimal extensions of larger trees
containing the subtree at `v` as a proper pendant subtree) in which `v` shares its color with
exactly one child, and `h_k(v)` the minimal extensions leaving `v` uncolored; `F_v`, `G_v` and
`H_v` are their generating polynomials.

**Theorem** (Alexeev and Alekseyev 2016, Lemma 1 and Theorem 2). At a leaf, `F_v = x` and
`G_v = H_v = 0`. At an internal vertex with children `u_1, …, u_d`,
`H_v = ∏ᵢ (F_{u_i} + H_{u_i})`, `G_v = ∑ᵢ (F_{u_i} + G_{u_i}) ∏_{j ≠ i} (F_{u_j} + H_{u_j})` and
`F_v + x H_v + G_v = x ∏ᵢ (F_{u_i} + H_{u_i} + (F_{u_i} + G_{u_i}) / x)`. At the root `r`,
`f_k(r) + h_k(r)` is the number of convex `k`-colorings of the leaves and `F_r(1) + H_r(1)` their
total; for a binary tree these are the counts `convexColoringCount` and `convexColoringTotal`.

## Main results

* `generatingFunction_recursion_and_root_count`: the leaf initialization, the three recurrences
  (the `G` recurrence with cleared denominators and the `F` recurrence with `Polynomial.divX`),
  and the identification of the root counts.

## Implementation notes

A nonempty connected vertex set of a rooted tree has a top vertex: it lies below that vertex and
contains the parent of each of its other vertices. Semiminimal extensions are described
intrinsically: every class is the smallest connected set containing its leaves and, for the class
of `v`, also `v`. A semiminimal extension satisfies this by transport along the embedding of the
pendant subtree; conversely, a larger tree is built by hanging `v`, a new leaf and the other
vertices from a new root, and the extension is completed there into a minimal one.

At an internal vertex, such an extension corresponds bijectively to the set `t` of children
sharing the color of `v` together with extensions of the child subtrees, semiminimal with the
child colored for children in `t` and minimal for the others: restriction to the child subtrees
is inverted by merging the classes of the children in `t` with `v`. This gives a product formula
for each `t`, and summing over `t` gives the three recurrences. Each convex leaf partition has
exactly one minimal extension, obtained by shrinking the classes of any extension, and the convex
partitions of a binary drawing correspond to the convex leaf partitions of its realization.

## References

* N. Alexeev and M. A. Alekseyev, "Combinatorial scoring of phylogenetic networks",
  arXiv:1602.02841 (2016), Lemma 1 and Theorem 2 (Section 2.1), doi:10.48550/arXiv.1602.02841;
  published in Lecture Notes in Computer Science 9797 (2016), 560–572,
  doi:10.1007/978-3-319-42634-1_45.
-/

@[expose] public section

namespace WantedExt.Biology.ConvexColoringRecursionWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open WantedExt.Biology.ComputationalBiology.ConvexColoringsWanted
open Polynomial

/-- A finite rooted tree, with vertices serving as distinct labels for its leaves. -/
structure RootedTree (n : ℕ) where
  graph : SimpleGraph (Fin n)
  root : Fin n
  isTree : graph.IsTree

/-- Edges oriented away from the root. -/
def Child {n : ℕ} (T : RootedTree n) (v u : Fin n) : Prop :=
  T.graph.Adj v u ∧ T.graph.dist T.root u = T.graph.dist T.root v + 1

open Classical in
noncomputable def children {n : ℕ} (T : RootedTree n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (Child T v)

/-- Internal vertices have arbitrary out-degree at least two. -/
def IsPhylogenetic {n : ℕ} (T : RootedTree n) : Prop :=
  ∀ v, (children T v).card = 0 ∨ 2 ≤ (children T v).card

open Classical in
/-- Vertices of the pendant subtree rooted at `v`, including `v`. -/
noncomputable def descendants {n : ℕ} (T : RootedTree n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (Relation.ReflTransGen (Child T) v)

open Classical in
noncomputable def subtreeLeaves {n : ℕ} (T : RootedTree n) (v : Fin n) : Finset (Fin n) :=
  (descendants T v).filter (fun u => children T u = ∅)

/-- Connectedness of a vertex set in the existing graph model. -/
def ConnectedVertices {n : ℕ} (T : RootedTree n) (B : Finset (Fin n)) : Prop :=
  (T.graph.induce (B : Set (Fin n))).Preconnected

/-- Nonempty color classes, up to renaming; vertices outside their union are uncolored. -/
abbrev Coloring (n : ℕ) := Finset (Finset (Fin n))

/-- A partial convex extension covering every leaf; every color occurs on a leaf. -/
def IsExtension {n : ℕ} (T : RootedTree n) (v : Fin n) (C : Coloring n) : Prop :=
  (∀ B ∈ C, B ⊆ descendants T v ∧ (B ∩ subtreeLeaves T v).Nonempty ∧
    ConnectedVertices T B) ∧
  (∀ B ∈ C, ∀ D ∈ C, B ≠ D → Disjoint B D) ∧
  ∀ a ∈ subtreeLeaves T v, ∃ B ∈ C, a ∈ B

/-- Each class is the smallest connected set spanning the leaves of that color. -/
def IsMinimal {n : ℕ} (T : RootedTree n) (v : Fin n) (C : Coloring n) : Prop :=
  IsExtension T v C ∧
  ∀ B ∈ C, ∀ S ⊆ B, B ∩ subtreeLeaves T v ⊆ S → ConnectedVertices T S → B ⊆ S

open Classical in
/-- Restrict an ambient coloring to a vertex set, discarding empty classes. -/
noncomputable def restrictColoring {n : ℕ} (C : Coloring n) (S : Finset (Fin n)) :
    Coloring n :=
  (C.image (fun B => B ∩ S)).filter Finset.Nonempty

/-- A semiminimal extension is the restriction of a minimal extension of a larger
phylogenetic tree containing this subtree as a proper pendant subtree. The embedding
identifies all vertices and edges of the two subtrees, including their roots. -/
def IsSemiminimal {n : ℕ} (T : RootedTree n) (v : Fin n) (C : Coloring n) : Prop :=
  IsExtension T v C ∧
  ∃ (m : ℕ) (U : RootedTree m) (w : Fin m) (e : Fin n ↪ Fin m) (D : Coloring m),
    IsPhylogenetic U ∧ w ≠ U.root ∧ e v = w ∧
    (descendants T v).image e = descendants U w ∧
    (∀ a ∈ descendants T v, ∀ b ∈ descendants T v,
      U.graph.Adj (e a) (e b) ↔ T.graph.Adj a b) ∧
    IsMinimal U U.root D ∧ C.image (fun B => B.image e) =
      restrictColoring D (descendants U w)

/-- The root shares its color with exactly `j` child roots. -/
def SharesChildren {n : ℕ} (T : RootedTree n) (v : Fin n) (C : Coloring n) (j : ℕ) : Prop :=
  ∃ B ∈ C, v ∈ B ∧ (children T v ∩ B).card = j

/-- The number of minimal extensions at `v` with exactly `k` colors in which `v` is a leaf or `v`
shares its color with at least two of its children. -/
noncomputable def fCount {n : ℕ} (T : RootedTree n) (v : Fin n) (k : ℕ) : ℕ :=
  Nat.card {C : Coloring n // C.card = k ∧ IsMinimal T v C ∧
    (children T v = ∅ ∨ ∃ j, 2 ≤ j ∧ SharesChildren T v C j)}

noncomputable def gCount {n : ℕ} (T : RootedTree n) (v : Fin n) (k : ℕ) : ℕ :=
  Nat.card {C : Coloring n // C.card = k ∧ IsSemiminimal T v C ∧ SharesChildren T v C 1}

noncomputable def hCount {n : ℕ} (T : RootedTree n) (v : Fin n) (k : ℕ) : ℕ :=
  Nat.card {C : Coloring n // C.card = k ∧ IsMinimal T v C ∧ ∀ B ∈ C, v ∉ B}

/-- The polynomial whose coefficient of `X ^ k` is `a k` for `k` from `0` to the number of leaves of
the subtree rooted at `v`, and `0` for larger `k`. -/
noncomputable def generatingPolynomial {n : ℕ} (T : RootedTree n) (v : Fin n)
    (a : ℕ → ℕ) : Polynomial ℕ :=
  ∑ k ∈ Finset.range ((subtreeLeaves T v).card + 1), monomial k (a k)

noncomputable def F {n : ℕ} (T : RootedTree n) (v : Fin n) : Polynomial ℕ :=
  generatingPolynomial T v (fCount T v)

noncomputable def G {n : ℕ} (T : RootedTree n) (v : Fin n) : Polynomial ℕ :=
  generatingPolynomial T v (gCount T v)

noncomputable def H {n : ℕ} (T : RootedTree n) (v : Fin n) : Polynomial ℕ :=
  generatingPolynomial T v (hCount T v)

/-- A partition of the leaves of the subtree rooted at `v` is convex when it is the leaf trace of
some extension (`IsExtension`): the blocks are exactly the intersections of its classes with those
leaves. -/
def IsConvexLeafPartition {n : ℕ} (T : RootedTree n) (v : Fin n)
    (P : Finpartition (subtreeLeaves T v)) : Prop :=
  ∃ C : Coloring n, IsExtension T v C ∧
    C.image (fun B => B ∩ subtreeLeaves T v) = P.parts

noncomputable def leafColoringCount {n : ℕ} (T : RootedTree n) (v : Fin n) (k : ℕ) : ℕ :=
  Nat.card {P : Finpartition (subtreeLeaves T v) //
    P.parts.card = k ∧ IsConvexLeafPartition T v P}

noncomputable def leafColoringTotal {n : ℕ} (T : RootedTree n) : ℕ :=
  ∑ k ∈ Finset.range ((subtreeLeaves T T.root).card + 1), leafColoringCount T T.root k

/-- A realization of an existing binary drawing using the general finite graph model. -/
def RepresentsBinary {α : Type} [DecidableEq α] {n : ℕ} (t : PlaneTree α)
    (T : RootedTree n) (e : Vert t ≃ Fin n) : Prop :=
  e (rootOf t) = T.root ∧
  (∀ a b, T.graph.Adj (e a) (e b) ↔ Adj t a b) ∧
  (leafFinset t).attach.image (fun a => e (leafVert t a.val a.property)) =
    subtreeLeaves T T.root


/-! ### Rooted trees: parents, descendants and leaves -/

section TreeBasics

variable {n : ℕ} {T : RootedTree n}

private theorem dist_le_of_mem_support {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (hw : w ∈ p.support) : G.dist u w ≤ p.length := by
  classical
  exact (SimpleGraph.dist_le (p.takeUntil w hw)).trans (p.length_takeUntil_le_length hw)

private theorem adj_child_or {a b : Fin n} (h : T.graph.Adj a b) : Child T a b ∨ Child T b a := by
  rcases T.isTree.dist_eq_dist_add_one_of_adj T.root h with h1 | h1
  · exact Or.inr ⟨h.symm, h1⟩
  · exact Or.inl ⟨h, h1⟩

private theorem child_unique {p p' u : Fin n} (h : Child T p u) (h' : Child T p' u) : p = p' := by
  classical
  obtain ⟨q, hq, -⟩ := T.isTree.connected.exists_path_of_dist T.root u
  have key : ∀ x, Child T x u → x = q.penultimate := by
    intro x hx
    apply T.isTree.isAcyclic.eq_penultimate_of_adj_end hq hx.1.symm
    by_contra hxq
    obtain ⟨P, hP, hPl⟩ := T.isTree.connected.exists_path_of_dist T.root x
    have hu := T.isTree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hP hq hx.1 hxq
    have h1 := dist_le_of_mem_support P hu
    have h2 := hx.2
    omega
  rw [key p h, key p' h']

private theorem exists_parent {u : Fin n} (hu : u ≠ T.root) : ∃ p, Child T p u := by
  obtain ⟨q, -, hql⟩ := T.isTree.connected.exists_path_of_dist u T.root
  cases q with
  | nil => exact absurd rfl hu
  | @cons _ w _ hadj r =>
    have h1 : T.graph.dist T.root w ≤ r.length := by
      rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_le r
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.dist_comm] at hql
    rcases adj_child_or hadj with h | h
    · have := h.2; omega
    · exact ⟨w, h⟩

private theorem not_child_root {p : Fin n} : ¬ Child T p T.root := by
  intro h
  have := h.2
  simp at this

private theorem mem_descendants {v u : Fin n} :
    u ∈ descendants T v ↔ Relation.ReflTransGen (Child T) v u := by
  simp [descendants]

private theorem mem_children {v u : Fin n} : u ∈ children T v ↔ Child T v u := by
  simp [children]

private theorem mem_subtreeLeaves {v u : Fin n} :
    u ∈ subtreeLeaves T v ↔ Relation.ReflTransGen (Child T) v u ∧ children T u = ∅ := by
  simp [subtreeLeaves, mem_descendants]

private theorem dist_le_of_rtg {v u : Fin n} (h : Relation.ReflTransGen (Child T) v u) :
    T.graph.dist T.root v ≤ T.graph.dist T.root u := by
  induction h with
  | refl => exact le_rfl
  | tail _ hc ih => have := hc.2; omega

private theorem eq_of_rtg_of_dist_le {v u : Fin n} (h : Relation.ReflTransGen (Child T) v u)
    (hd : T.graph.dist T.root u ≤ T.graph.dist T.root v) : u = v := by
  rcases h.cases_tail with rfl | ⟨w, hw, hc⟩
  · rfl
  · have := dist_le_of_rtg hw; have := hc.2; omega

private theorem rtg_antisymm {a b : Fin n} (h : Relation.ReflTransGen (Child T) a b)
    (h' : Relation.ReflTransGen (Child T) b a) : a = b :=
  (eq_of_rtg_of_dist_le h (dist_le_of_rtg h')).symm

private theorem parent_rtg {v u p : Fin n} (hu : Relation.ReflTransGen (Child T) v u) (hne : u ≠ v)
    (hp : Child T p u) : Relation.ReflTransGen (Child T) v p := by
  rcases hu.cases_tail with rfl | ⟨w, hw, hc⟩
  · exact absurd rfl hne
  · rwa [child_unique hp hc]

private theorem rtg_of_rtg_rtg {a b x : Fin n} (ha : Relation.ReflTransGen (Child T) a x)
    (hb : Relation.ReflTransGen (Child T) b x)
    (hd : T.graph.dist T.root a ≤ T.graph.dist T.root b) : Relation.ReflTransGen (Child T) a b := by
  induction hb with
  | refl => exact ha
  | @tail y x hby hyx ih =>
    apply ih
    have hxa : x ≠ a := by
      rintro rfl
      have := dist_le_of_rtg hby; have := hyx.2; omega
    exact parent_rtg ha hxa hyx

private theorem rtg_root (u : Fin n) : Relation.ReflTransGen (Child T) T.root u := by
  induction h : T.graph.dist T.root u using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    by_cases hu : u = T.root
    · subst hu; rfl
    · obtain ⟨p, hp⟩ := exists_parent hu
      exact (ih _ (by rw [← h, hp.2]; omega) p rfl).tail hp

private theorem child_eq_of_rtg {v u u' x : Fin n} (hu : Child T v u) (hu' : Child T v u')
    (hx : Relation.ReflTransGen (Child T) u x) (hx' : Relation.ReflTransGen (Child T) u' x) :
    u = u' := by
  have hd : T.graph.dist T.root u = T.graph.dist T.root u' := by rw [hu.2, hu'.2]
  exact (eq_of_rtg_of_dist_le (rtg_of_rtg_rtg hx hx' hd.le) hd.ge).symm

private theorem not_rtg_of_child {v u : Fin n} (hu : Child T v u) :
    ¬ Relation.ReflTransGen (Child T) u v := by
  intro h
  have := dist_le_of_rtg h; have := hu.2; omega

private theorem rtg_child_cases {v x : Fin n} (h : Relation.ReflTransGen (Child T) v x) :
    x = v ∨ ∃ u, Child T v u ∧ Relation.ReflTransGen (Child T) u x := by
  rcases h.cases_head with rfl | h
  · exact Or.inl rfl
  · exact Or.inr h

private theorem adj_rtg {c a b : Fin n} (ha : Relation.ReflTransGen (Child T) c a)
    (hab : T.graph.Adj a b) : Relation.ReflTransGen (Child T) c b ∨ (a = c ∧ Child T b a) := by
  rcases adj_child_or hab with h | h
  · exact Or.inl (ha.tail h)
  · by_cases hac : a = c
    · exact Or.inr ⟨hac, h⟩
    · exact Or.inl (parent_rtg ha hac h)

private theorem subtreeLeaves_nonempty (v : Fin n) : (subtreeLeaves T v).Nonempty := by
  obtain ⟨u, hu, hmax⟩ := (descendants T v).exists_max_image (fun x => T.graph.dist T.root x)
    ⟨v, mem_descendants.2 .refl⟩
  refine ⟨u, mem_subtreeLeaves.2 ⟨mem_descendants.1 hu, ?_⟩⟩
  refine Finset.eq_empty_of_forall_notMem fun w hw => ?_
  have hc := mem_children.1 hw
  have := hmax w (mem_descendants.2 ((mem_descendants.1 hu).tail hc))
  have := hc.2
  omega

private theorem leaf_of_mem_subtreeLeaves {v u : Fin n} (h : u ∈ subtreeLeaves T v) :
    children T u = ∅ := (mem_subtreeLeaves.1 h).2

private theorem not_mem_subtreeLeaves_self {v : Fin n} (hv : (children T v).Nonempty) :
    v ∉ subtreeLeaves T v := by
  intro h
  rw [leaf_of_mem_subtreeLeaves h] at hv
  simp at hv

private theorem mem_subtreeLeaves_of_child {v u x : Fin n} (hu : Child T v u)
    (hx : x ∈ subtreeLeaves T u) : x ∈ subtreeLeaves T v := by
  rw [mem_subtreeLeaves] at hx ⊢
  exact ⟨(Relation.ReflTransGen.single hu).trans hx.1, hx.2⟩

private theorem subtreeLeaves_child_iff {v u x : Fin n} (hu : Child T v u)
    (hx : Relation.ReflTransGen (Child T) u x) : x ∈ subtreeLeaves T v ↔ x ∈ subtreeLeaves T u := by
  simp only [mem_subtreeLeaves]
  exact ⟨fun h => ⟨hx, h.2⟩, fun h => ⟨(Relation.ReflTransGen.single hu).trans hx, h.2⟩⟩

private theorem exists_child_of_mem_subtreeLeaves {v x : Fin n} (hv : (children T v).Nonempty)
    (hx : x ∈ subtreeLeaves T v) : ∃ u, Child T v u ∧ x ∈ subtreeLeaves T u := by
  rcases rtg_child_cases (mem_subtreeLeaves.1 hx).1 with rfl | ⟨u, hu, hux⟩
  · exact absurd hx (not_mem_subtreeLeaves_self hv)
  · exact ⟨u, hu, mem_subtreeLeaves.2 ⟨hux, (mem_subtreeLeaves.1 hx).2⟩⟩

end TreeBasics

/-! ### Connected vertex sets have a top vertex -/

section Connected

variable {n : ℕ} {T : RootedTree n}

/-- A vertex set rooted at `t`: it contains `t`, lies below `t`, and is closed under taking
parents except at `t`. -/
private def Rooted (T : RootedTree n) (B : Finset (Fin n)) (t : Fin n) : Prop :=
  t ∈ B ∧ (∀ x ∈ B, Relation.ReflTransGen (Child T) t x) ∧
    ∀ x ∈ B, x ≠ t → ∃ p ∈ B, Child T p x

private theorem connected_of_rooted {B : Finset (Fin n)} {t : Fin n} (h : Rooted T B t) :
    ConnectedVertices T B := by
  have key : ∀ x (hx : x ∈ B),
      (T.graph.induce (B : Set (Fin n))).Reachable ⟨t, h.1⟩ ⟨x, hx⟩ := by
    intro x hx
    induction hd : T.graph.dist T.root x using Nat.strong_induction_on generalizing x with
    | _ k ih =>
      by_cases hxt : x = t
      · subst hxt; rfl
      · obtain ⟨p, hpB, hp⟩ := h.2.2 x hx hxt
        exact (ih _ (by rw [← hd, hp.2]; omega) p hpB rfl).trans
          (SimpleGraph.Adj.reachable (G := T.graph.induce (B : Set (Fin n)))
            (u := ⟨p, hpB⟩) (v := ⟨x, hx⟩) hp.1)
  intro a b
  exact (key a a.2).symm.trans (key b b.2)

private theorem connected_empty : ConnectedVertices T ∅ := by
  intro a
  exact absurd a.2 (by simp)

private theorem rooted_of_connected {B : Finset (Fin n)} (h : ConnectedVertices T B)
    (hne : B.Nonempty) : ∃ t, Rooted T B t := by
  obtain ⟨t, ht, hmin⟩ := B.exists_min_image (fun x => T.graph.dist T.root x) hne
  let D : Fin n → Prop := fun y => Relation.ReflTransGen (fun a b => Child T a b ∧ b ∈ B) t y
  have hD_mem : ∀ y, D y → y ∈ B := fun y hy => by
    rcases hy.cases_tail with rfl | ⟨_, _, _, hb⟩
    · exact ht
    · exact hb
  have step : ∀ a c, D a → T.graph.Adj a c → c ∈ B → D c := by
    intro a c ha hac hc
    rcases adj_child_or hac with h1 | h1
    · exact ha.tail ⟨h1, hc⟩
    · rcases ha.cases_tail with rfl | ⟨a', ha', h2, -⟩
      · have := hmin c hc; have := h1.2; omega
      · rwa [child_unique h1 h2]
  have hall : ∀ y (hy : y ∈ B), D y := by
    intro y hy
    have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (h ⟨t, ht⟩ ⟨y, hy⟩)
    have : ∀ z : (B : Set (Fin n)),
        Relation.ReflTransGen (T.graph.induce (B : Set (Fin n))).Adj ⟨t, ht⟩ z → D z := by
      intro z hz
      induction hz with
      | refl => exact .refl
      | @tail b c _ hbc ih => exact step b.1 c.1 ih hbc c.2
    exact this _ hr
  refine ⟨t, ht, fun x hx => ?_, fun x hx hxt => ?_⟩
  · exact Relation.ReflTransGen.mono (fun a b (h : Child T a b ∧ b ∈ B) => h.1) _ _ (hall x hx)
  · rcases (hall x hx).cases_tail with h | ⟨p, hp, hpx, -⟩
    · exact absurd h hxt
    · exact ⟨p, hD_mem p hp, hpx⟩

private theorem Rooted.anc {B : Finset (Fin n)} {t : Fin n} (h : Rooted T B t) {y a : Fin n}
    (hy : y ∈ B) (hta : Relation.ReflTransGen (Child T) t a)
    (hay : Relation.ReflTransGen (Child T) a y) : a ∈ B := by
  induction hay with
  | refl => exact hy
  | @tail z y hz hzy ih =>
    apply ih
    have hyt : y ≠ t := by
      rintro rfl
      have := dist_le_of_rtg hta; have := dist_le_of_rtg hz; have := hzy.2; omega
    obtain ⟨p, hp, hpy⟩ := h.2.2 y hy hyt
    rwa [child_unique hzy hpy]

private theorem Rooted.unique {B : Finset (Fin n)} {t t' : Fin n} (h : Rooted T B t)
    (h' : Rooted T B t') : t = t' :=
  rtg_antisymm (h.2.1 t' h'.1) (h'.2.1 t h.1)

/-- A connected set containing `t` and lying below `t` is rooted at `t`. -/
private theorem rooted_of_connected_of_mem {B : Finset (Fin n)} {t : Fin n}
    (h : ConnectedVertices T B) (ht : t ∈ B) (hB : ∀ x ∈ B, Relation.ReflTransGen (Child T) t x) :
    Rooted T B t := by
  obtain ⟨t', ht'⟩ := rooted_of_connected h ⟨t, ht⟩
  have : t' = t := rtg_antisymm (ht'.2.1 t ht) (hB t' ht'.1)
  exact this ▸ ht'

/-- The part of a rooted set below a vertex `c` of it is rooted at `c`. -/
private theorem Rooted.inter_desc {B : Finset (Fin n)} {t c : Fin n} (h : Rooted T B t)
    (hc : c ∈ B) : Rooted T (B ∩ descendants T c) c := by
  refine ⟨Finset.mem_inter.2 ⟨hc, mem_descendants.2 .refl⟩, fun x hx => ?_, fun x hx hxc => ?_⟩
  · exact mem_descendants.1 (Finset.mem_inter.1 hx).2
  · obtain ⟨hxB, hxc'⟩ := Finset.mem_inter.1 hx
    have hxc' := mem_descendants.1 hxc'
    have hxt : x ≠ t := by
      rintro rfl
      exact hxc (rtg_antisymm (h.2.1 c hc) hxc')
    obtain ⟨p, hp, hpx⟩ := h.2.2 x hxB hxt
    exact ⟨p, Finset.mem_inter.2 ⟨hp, mem_descendants.2 (parent_rtg hxc' hxc hpx)⟩, hpx⟩

end Connected

/-! ### Root-minimal extensions and restriction to a child subtree -/

section RootMin

variable {n : ℕ} {T : RootedTree n}

/-- An extension in which every class is the smallest connected set containing its leaves and,
for the class of `v`, also `v`. This is the intrinsic description of semiminimal extensions. -/
private def RootMin (T : RootedTree n) (v : Fin n) (C : Coloring n) : Prop :=
  IsExtension T v C ∧ ∀ B ∈ C, ∀ S ⊆ B, B ∩ subtreeLeaves T v ⊆ S → (v ∈ B → v ∈ S) →
    ConnectedVertices T S → B ⊆ S

private theorem IsMinimal.rootMin {v : Fin n} {C : Coloring n} (h : IsMinimal T v C) :
    RootMin T v C :=
  ⟨h.1, fun B hB S hS hL _ hc => h.2 B hB S hS hL hc⟩

private theorem mem_restrictColoring {C : Coloring n} {S B' : Finset (Fin n)} :
    B' ∈ restrictColoring C S ↔ ∃ B ∈ C, B ∩ S = B' ∧ B'.Nonempty := by
  simp only [restrictColoring, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨B, hB, h⟩, hne⟩
    exact ⟨B, hB, h, hne⟩
  · rintro ⟨B, hB, h, hne⟩
    exact ⟨⟨B, hB, h⟩, hne⟩

private theorem IsExtension.subset {v : Fin n} {C : Coloring n} (h : IsExtension T v C)
    {B : Finset (Fin n)} (hB : B ∈ C) {x : Fin n} (hx : x ∈ B) :
    Relation.ReflTransGen (Child T) v x :=
  mem_descendants.1 ((h.1 B hB).1 hx)

private theorem IsExtension.nonempty {v : Fin n} {C : Coloring n} (h : IsExtension T v C)
    {B : Finset (Fin n)} (hB : B ∈ C) : B.Nonempty :=
  ((h.1 B hB).2.1).mono Finset.inter_subset_left

private theorem IsExtension.eq_of_mem {v : Fin n} {C : Coloring n} (h : IsExtension T v C)
    {B D : Finset (Fin n)} (hB : B ∈ C) (hD : D ∈ C) {x : Fin n} (hxB : x ∈ B) (hxD : x ∈ D) :
    B = D := by
  by_contra hne
  exact Finset.disjoint_left.1 (h.2.1 B hB D hD hne) hxB hxD

/-- A class avoiding `v` lies below a single child of `v`. -/
private theorem IsExtension.below_child {v : Fin n} {C : Coloring n} (h : IsExtension T v C)
    {B : Finset (Fin n)} (hB : B ∈ C) (hvB : v ∉ B) :
    ∃ u, Child T v u ∧ ∀ x ∈ B, Relation.ReflTransGen (Child T) u x := by
  obtain ⟨t, ht⟩ := rooted_of_connected (h.1 B hB).2.2 (h.nonempty hB)
  rcases rtg_child_cases (h.subset hB ht.1) with htv | ⟨u, hu, hut⟩
  · exact absurd (htv ▸ ht.1) hvB
  · exact ⟨u, hu, fun x hx => hut.trans (ht.2.1 x hx)⟩

private theorem IsExtension.rooted {v : Fin n} {C : Coloring n} (h : IsExtension T v C)
    {B : Finset (Fin n)} (hB : B ∈ C) (hvB : v ∈ B) : Rooted T B v :=
  rooted_of_connected_of_mem (h.1 B hB).2.2 hvB fun _ hx => h.subset hB hx

private theorem Rooted.child_mem {B : Finset (Fin n)} {v u x : Fin n} (h : Rooted T B v)
    (hu : Child T v u) (hx : x ∈ B) (hux : Relation.ReflTransGen (Child T) u x) : u ∈ B :=
  h.anc hx (Relation.ReflTransGen.single hu) hux

/-- In an extension at an internal vertex, the class of the vertex contains one of its
children. -/
private theorem IsExtension.exists_child_mem {v : Fin n} {C : Coloring n} (h : IsExtension T v C)
    (hv : (children T v).Nonempty) {B : Finset (Fin n)} (hB : B ∈ C) (hvB : v ∈ B) :
    ∃ u, Child T v u ∧ u ∈ B := by
  obtain ⟨l, hl⟩ := (h.1 B hB).2.1
  obtain ⟨hlB, hlL⟩ := Finset.mem_inter.1 hl
  obtain ⟨u, hu, hlu⟩ := exists_child_of_mem_subtreeLeaves hv hlL
  exact ⟨u, hu, (h.rooted hB hvB).child_mem hu hlB (mem_subtreeLeaves.1 hlu).1⟩

private theorem IsExtension.inter_eq_of_not_mem {v u : Fin n} {C : Coloring n}
    (h : IsExtension T v C) (hu : Child T v u) {B : Finset (Fin n)} (hB : B ∈ C) (hvB : v ∉ B)
    (hne : (B ∩ descendants T u).Nonempty) : B ∩ descendants T u = B := by
  obtain ⟨u', hu', hB'⟩ := h.below_child hB hvB
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxB, hxu⟩ := Finset.mem_inter.1 hx
  have : u' = u := child_eq_of_rtg hu' hu (hB' x hxB) (mem_descendants.1 hxu)
  subst this
  exact Finset.inter_eq_left.2 fun y hy => mem_descendants.2 (hB' y hy)

/-- The restriction of a root-minimal extension to a child subtree is root-minimal. -/
private theorem RootMin.restrict {v u : Fin n} {C : Coloring n} (hC : RootMin T v C)
    (hu : Child T v u) : RootMin T u (restrictColoring C (descendants T u)) := by
  have hE := hC.1
  refine ⟨⟨fun B' hB' => ?_, fun B1 hB1 B2 hB2 hne => ?_, fun a ha => ?_⟩, ?_⟩
  · obtain ⟨B, hB, rfl, hne⟩ := mem_restrictColoring.1 hB'
    refine ⟨Finset.inter_subset_right, ?_, ?_⟩
    · by_cases hvB : v ∈ B
      · have hR := hE.rooted hB hvB
        obtain ⟨y, hy⟩ := hne
        have hub : u ∈ B := hR.child_mem hu (Finset.mem_inter.1 hy).1
          (mem_descendants.1 (Finset.mem_inter.1 hy).2)
        by_contra hL
        have hsub := hC.2 B hB (B.filter fun x => x ∉ descendants T u) (Finset.filter_subset _ _)
          (fun x hx => by
            obtain ⟨hxB, hxL⟩ := Finset.mem_inter.1 hx
            refine Finset.mem_filter.2 ⟨hxB, fun hxu => hL ⟨x, ?_⟩⟩
            exact Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨hxB, hxu⟩,
              (subtreeLeaves_child_iff hu (mem_descendants.1 hxu)).1 hxL⟩)
          (fun _ => Finset.mem_filter.2 ⟨hvB, fun h => not_rtg_of_child hu (mem_descendants.1 h)⟩)
          (connected_of_rooted ⟨Finset.mem_filter.2
            ⟨hvB, fun h => not_rtg_of_child hu (mem_descendants.1 h)⟩,
            fun x hx => hR.2.1 x (Finset.mem_filter.1 hx).1, fun x hx hxv => by
              obtain ⟨hxB, hxu⟩ := Finset.mem_filter.1 hx
              obtain ⟨p, hp, hpx⟩ := hR.2.2 x hxB hxv
              exact ⟨p, Finset.mem_filter.2 ⟨hp, fun hpu =>
                hxu (mem_descendants.2 ((mem_descendants.1 hpu).tail hpx))⟩, hpx⟩⟩)
        exact (Finset.mem_filter.1 (hsub hub)).2 (mem_descendants.2 .refl)
      · rw [hE.inter_eq_of_not_mem hu hB hvB hne]
        obtain ⟨x, hx⟩ := (hE.1 B hB).2.1
        obtain ⟨hxB, hxL⟩ := Finset.mem_inter.1 hx
        have hxu : x ∈ descendants T u :=
          Finset.inter_eq_left.1 (hE.inter_eq_of_not_mem hu hB hvB hne) hxB
        exact ⟨x, Finset.mem_inter.2 ⟨hxB,
          (subtreeLeaves_child_iff hu (mem_descendants.1 hxu)).1 hxL⟩⟩
    · by_cases hvB : v ∈ B
      · have hR := hE.rooted hB hvB
        obtain ⟨y, hy⟩ := hne
        have hub : u ∈ B := hR.child_mem hu (Finset.mem_inter.1 hy).1
          (mem_descendants.1 (Finset.mem_inter.1 hy).2)
        exact connected_of_rooted (hR.inter_desc hub)
      · rw [hE.inter_eq_of_not_mem hu hB hvB hne]
        exact (hE.1 B hB).2.2
  · obtain ⟨D1, hD1, rfl, -⟩ := mem_restrictColoring.1 hB1
    obtain ⟨D2, hD2, rfl, -⟩ := mem_restrictColoring.1 hB2
    have : D1 ≠ D2 := fun h => hne (h ▸ rfl)
    exact (hE.2.1 D1 hD1 D2 hD2 this).mono Finset.inter_subset_left Finset.inter_subset_left
  · obtain ⟨B, hB, haB⟩ := hE.2.2 a (mem_subtreeLeaves_of_child hu ha)
    have hau : a ∈ B ∩ descendants T u :=
      Finset.mem_inter.2 ⟨haB, mem_descendants.2 (mem_subtreeLeaves.1 ha).1⟩
    exact ⟨_, mem_restrictColoring.2 ⟨B, hB, rfl, ⟨a, hau⟩⟩, hau⟩
  · intro B' hB' S hS hL hu' hconn
    obtain ⟨B, hB, rfl, hne⟩ := mem_restrictColoring.1 hB'
    by_cases hvB : v ∈ B
    · have hR := hE.rooted hB hvB
      obtain ⟨y, hy⟩ := hne
      have hub : u ∈ B := hR.child_mem hu (Finset.mem_inter.1 hy).1
        (mem_descendants.1 (Finset.mem_inter.1 hy).2)
      have huS : u ∈ S := hu' (Finset.mem_inter.2 ⟨hub, mem_descendants.2 .refl⟩)
      have hSr : Rooted T S u := rooted_of_connected_of_mem hconn huS fun x hx =>
        mem_descendants.1 (Finset.mem_inter.1 (hS hx)).2
      have hsub := hC.2 B hB ((B.filter fun x => x ∉ descendants T u) ∪ S)
        (Finset.union_subset (Finset.filter_subset _ _)
          (hS.trans Finset.inter_subset_left))
        (fun x hx => by
          obtain ⟨hxB, hxL⟩ := Finset.mem_inter.1 hx
          by_cases hxu : x ∈ descendants T u
          · exact Finset.mem_union_right _ (hL (Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨hxB, hxu⟩,
              (subtreeLeaves_child_iff hu (mem_descendants.1 hxu)).1 hxL⟩))
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hxB, hxu⟩))
        (fun _ => Finset.mem_union_left _ (Finset.mem_filter.2
          ⟨hvB, fun h => not_rtg_of_child hu (mem_descendants.1 h)⟩))
        (connected_of_rooted ⟨Finset.mem_union_left _ (Finset.mem_filter.2
          ⟨hvB, fun h => not_rtg_of_child hu (mem_descendants.1 h)⟩), fun x hx => by
            rcases Finset.mem_union.1 hx with hx | hx
            · exact hR.2.1 x (Finset.mem_filter.1 hx).1
            · exact hR.2.1 x (Finset.mem_inter.1 (hS hx)).1, fun x hx hxv => by
            rcases Finset.mem_union.1 hx with hx | hx
            · obtain ⟨hxB, hxu⟩ := Finset.mem_filter.1 hx
              obtain ⟨p, hp, hpx⟩ := hR.2.2 x hxB hxv
              exact ⟨p, Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, fun hpu =>
                hxu (mem_descendants.2 ((mem_descendants.1 hpu).tail hpx))⟩), hpx⟩
            · by_cases hxu : x = u
              · subst hxu
                exact ⟨v, Finset.mem_union_left _ (Finset.mem_filter.2
                  ⟨hvB, fun h => not_rtg_of_child hu (mem_descendants.1 h)⟩), hu⟩
              · obtain ⟨p, hp, hpx⟩ := hSr.2.2 x hx hxu
                exact ⟨p, Finset.mem_union_right _ hp, hpx⟩⟩)
      intro x hx
      obtain ⟨hxB, hxu⟩ := Finset.mem_inter.1 hx
      rcases Finset.mem_union.1 (hsub hxB) with h | h
      · exact absurd hxu (Finset.mem_filter.1 h).2
      · exact h
    · rw [hE.inter_eq_of_not_mem hu hB hvB hne] at hS hL ⊢
      refine hC.2 B hB S hS (fun x hx => hL ?_) (fun h => absurd h hvB) hconn
      obtain ⟨hxB, hxL⟩ := Finset.mem_inter.1 hx
      have hxu : x ∈ descendants T u :=
        Finset.inter_eq_left.1 (hE.inter_eq_of_not_mem hu hB hvB hne) hxB
      exact Finset.mem_inter.2 ⟨hxB, (subtreeLeaves_child_iff hu (mem_descendants.1 hxu)).1 hxL⟩

/-- If no class contains both `v` and the child `u`, the restriction to `u` is minimal. -/
private theorem RootMin.restrict_minimal {v u : Fin n} {C : Coloring n} (hC : RootMin T v C)
    (hu : Child T v u) (hnot : ¬ ∃ B ∈ C, v ∈ B ∧ u ∈ B) :
    IsMinimal T u (restrictColoring C (descendants T u)) := by
  refine ⟨(hC.restrict hu).1, fun B' hB' S hS hL hconn => ?_⟩
  obtain ⟨B, hB, rfl, hne⟩ := mem_restrictColoring.1 hB'
  have hvB : v ∉ B := by
    intro hvB
    obtain ⟨y, hy⟩ := hne
    exact hnot ⟨B, hB, hvB, (hC.1.rooted hB hvB).child_mem hu (Finset.mem_inter.1 hy).1
      (mem_descendants.1 (Finset.mem_inter.1 hy).2)⟩
  have heq := hC.1.inter_eq_of_not_mem hu hB hvB hne
  rw [heq] at hS hL ⊢
  refine hC.2 B hB S hS (fun x hx => hL ?_) (fun h => absurd h hvB) hconn
  obtain ⟨hxB, hxL⟩ := Finset.mem_inter.1 hx
  have hxu : x ∈ descendants T u := Finset.inter_eq_left.1 heq hxB
  exact Finset.mem_inter.2 ⟨hxB, (subtreeLeaves_child_iff hu (mem_descendants.1 hxu)).1 hxL⟩

end RootMin

/-! ### Joining colorings of the child subtrees -/

section Join

variable {n : ℕ} {T : RootedTree n}

/-- The classes kept unchanged from the coloring of the child subtree at `u`: all of them, except
the class of `u` when `u` is to share the color of the parent. -/
private def keepPart (t : Finset (Fin n)) (τ : Fin n → Coloring n) (u : Fin n) : Coloring n :=
  if u ∈ t then (τ u).filter (fun B => u ∉ B) else τ u

/-- The class of the parent `v`: `v` together with the classes of the children in `t`. -/
private def mergedClass (v : Fin n) (t : Finset (Fin n)) (τ : Fin n → Coloring n) :
    Finset (Fin n) :=
  insert v (t.biUnion fun u => ((τ u).filter (fun B => u ∈ B)).biUnion id)

/-- The coloring of the subtree at `v` assembled from colorings `τ u` of the child subtrees, with
`v` sharing the color of exactly the children in `t` (and uncolored when `t` is empty). -/
private def joinCol (K : Finset (Fin n)) (v : Fin n) (t : Finset (Fin n))
    (τ : Fin n → Coloring n) : Coloring n :=
  if t = ∅ then K.biUnion (keepPart t τ) else insert (mergedClass v t τ) (K.biUnion (keepPart t τ))

/-- The children of `v` sharing its color. -/
private noncomputable def shareSet (T : RootedTree n) (v : Fin n) (C : Coloring n) :
    Finset (Fin n) :=
  (children T v).filter fun u => ∃ B ∈ C, v ∈ B ∧ u ∈ B

private theorem mem_mergedClass {v : Fin n} {t : Finset (Fin n)} {τ : Fin n → Coloring n}
    {x : Fin n} : x ∈ mergedClass v t τ ↔ x = v ∨ ∃ u ∈ t, ∃ B ∈ τ u, u ∈ B ∧ x ∈ B := by
  simp only [mergedClass, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter, id]
  constructor
  · rintro (h | ⟨u, hu, B, ⟨hB, huB⟩, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u, hu, B, hB, huB, hx⟩
  · rintro (h | ⟨u, hu, B, hB, huB, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u, hu, B, ⟨hB, huB⟩, hx⟩

private theorem mem_keepPart {t : Finset (Fin n)} {τ : Fin n → Coloring n} {u : Fin n}
    {B : Finset (Fin n)} : B ∈ keepPart t τ u ↔ B ∈ τ u ∧ (u ∈ t → u ∉ B) := by
  unfold keepPart
  split_ifs with h
  · simp [h]
  · simp [h]

private theorem mem_joinCol {K : Finset (Fin n)} {v : Fin n} {t : Finset (Fin n)}
    {τ : Fin n → Coloring n} {B : Finset (Fin n)} :
    B ∈ joinCol K v t τ ↔ (t.Nonempty ∧ B = mergedClass v t τ) ∨ ∃ u ∈ K, B ∈ keepPart t τ u := by
  unfold joinCol
  split_ifs with h
  · simp [h]
  · simp [Finset.nonempty_iff_ne_empty.2 h]

private theorem mem_shareSet {v u : Fin n} {C : Coloring n} :
    u ∈ shareSet T v C ↔ Child T v u ∧ ∃ B ∈ C, v ∈ B ∧ u ∈ B := by
  simp [shareSet, mem_children]

/-- Hypotheses on the colorings of the child subtrees used to build a coloring at `v`. -/
private structure JoinData (T : RootedTree n) (v : Fin n) (t : Finset (Fin n))
    (τ : Fin n → Coloring n) : Prop where
  sub : t ⊆ children T v
  ext : ∀ u ∈ children T v, IsExtension T u (τ u)
  shared : ∀ u ∈ t, RootMin T u (τ u) ∧ ∃ B ∈ τ u, u ∈ B
  unshared : ∀ u ∈ children T v, u ∉ t → IsMinimal T u (τ u)

private theorem JoinData.child {v : Fin n} {t : Finset (Fin n)} {τ : Fin n → Coloring n}
    (hd : JoinData T v t τ) {u : Fin n} (hu : u ∈ t) : Child T v u :=
  mem_children.1 (hd.sub hu)

/-- The part of the merged class below a child `u` is the class of `u`. -/
private theorem JoinData.merged_below {v : Fin n} {t : Finset (Fin n)} {τ : Fin n → Coloring n}
    (hd : JoinData T v t τ) {u x : Fin n} (hu : Child T v u) (hx : x ∈ mergedClass v t τ)
    (hux : Relation.ReflTransGen (Child T) u x) :
    u ∈ t ∧ ∀ B ∈ τ u, u ∈ B → x ∈ B := by
  rcases mem_mergedClass.1 hx with rfl | ⟨u', hu', B', hB', huB', hxB'⟩
  · exact absurd hux (not_rtg_of_child hu)
  · have hu'c := hd.child hu'
    have hE := hd.ext u' (hd.sub hu')
    have : u' = u := child_eq_of_rtg hu'c hu (hE.subset hB' hxB') hux
    subst this
    exact ⟨hu', fun B hB huB => hE.eq_of_mem hB' hB huB' huB ▸ hxB'⟩

private theorem JoinData.merged_inter {v : Fin n} {t : Finset (Fin n)} {τ : Fin n → Coloring n}
    (hd : JoinData T v t τ) {u : Fin n} (hu : u ∈ t) {B : Finset (Fin n)} (hB : B ∈ τ u)
    (huB : u ∈ B) : mergedClass v t τ ∩ descendants T u = B := by
  ext x
  rw [Finset.mem_inter]
  constructor
  · rintro ⟨hx, hxu⟩
    exact (hd.merged_below (hd.child hu) hx (mem_descendants.1 hxu)).2 B hB huB
  · intro hx
    exact ⟨mem_mergedClass.2 (Or.inr ⟨u, hu, B, hB, huB, hx⟩),
      (hd.ext u (hd.sub hu)).1 B hB |>.1 hx⟩

private theorem JoinData.keep_below {v : Fin n} {t : Finset (Fin n)} {τ : Fin n → Coloring n}
    (hd : JoinData T v t τ) {u : Fin n} (hu : u ∈ children T v) {B : Finset (Fin n)}
    (hB : B ∈ keepPart t τ u) {x : Fin n} (hx : x ∈ B) : Relation.ReflTransGen (Child T) u x :=
  (hd.ext u hu).subset (mem_keepPart.1 hB).1 hx

private theorem JoinData.v_not_mem_keep {v : Fin n} {t : Finset (Fin n)}
    {τ : Fin n → Coloring n} (hd : JoinData T v t τ) {u : Fin n} (hu : u ∈ children T v)
    {B : Finset (Fin n)} (hB : B ∈ keepPart t τ u) : v ∉ B := fun hv =>
  not_rtg_of_child (mem_children.1 hu) (hd.keep_below hu hB hv)

private theorem JoinData.disjoint_merged_keep {v : Fin n} {t : Finset (Fin n)}
    {τ : Fin n → Coloring n} (hd : JoinData T v t τ) {u : Fin n} (hu : u ∈ children T v)
    {B : Finset (Fin n)} (hB : B ∈ keepPart t τ u) : Disjoint (mergedClass v t τ) B := by
  refine Finset.disjoint_left.2 fun x hxM hxB => ?_
  obtain ⟨hut, hall⟩ := hd.merged_below (mem_children.1 hu) hxM (hd.keep_below hu hB hxB)
  obtain ⟨B', hB', huB'⟩ := (hd.shared u hut).2
  have := (hd.ext u hu).eq_of_mem hB' (mem_keepPart.1 hB).1 (hall B' hB' huB') hxB
  exact (mem_keepPart.1 hB).2 hut (this ▸ huB')

private theorem JoinData.disjoint_keep {v : Fin n} {t : Finset (Fin n)} {τ : Fin n → Coloring n}
    (hd : JoinData T v t τ) {u₁ u₂ : Fin n} (hu₁ : u₁ ∈ children T v) (hu₂ : u₂ ∈ children T v)
    {B₁ B₂ : Finset (Fin n)} (hB₁ : B₁ ∈ keepPart t τ u₁) (hB₂ : B₂ ∈ keepPart t τ u₂)
    (hne : B₁ ≠ B₂) : Disjoint B₁ B₂ := by
  by_cases h : u₁ = u₂
  · subst h
    exact (hd.ext u₁ hu₁).2.1 B₁ (mem_keepPart.1 hB₁).1 B₂ (mem_keepPart.1 hB₂).1 hne
  · refine Finset.disjoint_left.2 fun x hx₁ hx₂ => h ?_
    exact child_eq_of_rtg (mem_children.1 hu₁) (mem_children.1 hu₂) (hd.keep_below hu₁ hB₁ hx₁)
      (hd.keep_below hu₂ hB₂ hx₂)

private theorem JoinData.keep_eq_of_mem {v : Fin n} {t : Finset (Fin n)}
    {τ : Fin n → Coloring n} (hd : JoinData T v t τ) {u₁ u₂ : Fin n} (hu₁ : u₁ ∈ children T v)
    (hu₂ : u₂ ∈ children T v) {B : Finset (Fin n)} (hB₁ : B ∈ keepPart t τ u₁)
    (hB₂ : B ∈ keepPart t τ u₂) : u₁ = u₂ := by
  obtain ⟨x, hx⟩ := (hd.ext u₁ hu₁).nonempty (mem_keepPart.1 hB₁).1
  exact child_eq_of_rtg (mem_children.1 hu₁) (mem_children.1 hu₂) (hd.keep_below hu₁ hB₁ hx)
    (hd.keep_below hu₂ hB₂ hx)

/-- The joined coloring is root-minimal at `v`, and `v` shares its color exactly with `t`. -/
private theorem JoinData.rootMin {v : Fin n} {t : Finset (Fin n)} {τ : Fin n → Coloring n}
    (hd : JoinData T v t τ) (hv : (children T v).Nonempty) :
    RootMin T v (joinCol (children T v) v t τ) ∧
      shareSet T v (joinCol (children T v) v t τ) = t := by
  have hMsub : ∀ x ∈ mergedClass v t τ, Relation.ReflTransGen (Child T) v x := by
    intro x hx
    rcases mem_mergedClass.1 hx with rfl | ⟨u, hu, B, hB, -, hxB⟩
    · exact .refl
    · exact (Relation.ReflTransGen.single (hd.child hu)).trans
        ((hd.ext u (hd.sub hu)).subset hB hxB)
  have hMroot : Rooted T (mergedClass v t τ) v := by
    refine ⟨mem_mergedClass.2 (Or.inl rfl), hMsub, fun x hx hxv => ?_⟩
    rcases mem_mergedClass.1 hx with h | ⟨u, hu, B, hB, huB, hxB⟩
    · exact absurd h hxv
    · by_cases hxu : x = u
      · subst hxu
        exact ⟨v, mem_mergedClass.2 (Or.inl rfl), hd.child hu⟩
      · obtain ⟨p, hp, hpx⟩ := ((hd.ext u (hd.sub hu)).rooted hB huB).2.2 x hxB hxu
        exact ⟨p, mem_mergedClass.2 (Or.inr ⟨u, hu, B, hB, huB, hp⟩), hpx⟩
  refine ⟨⟨⟨fun B hB => ?_, fun B₁ hB₁ B₂ hB₂ hne => ?_, fun a ha => ?_⟩, ?_⟩, ?_⟩
  · rcases mem_joinCol.1 hB with ⟨htne, rfl⟩ | ⟨u, hu, hBu⟩
    · refine ⟨fun x hx => mem_descendants.2 (hMsub x hx), ?_, connected_of_rooted hMroot⟩
      obtain ⟨u, hu⟩ := htne
      obtain ⟨B, hB, huB⟩ := (hd.shared u hu).2
      obtain ⟨l, hl⟩ := ((hd.ext u (hd.sub hu)).1 B hB).2.1
      obtain ⟨hlB, hlL⟩ := Finset.mem_inter.1 hl
      exact ⟨l, Finset.mem_inter.2 ⟨mem_mergedClass.2 (Or.inr ⟨u, hu, B, hB, huB, hlB⟩),
        mem_subtreeLeaves_of_child (hd.child hu) hlL⟩⟩
    · have hE := (hd.ext u hu).1 B (mem_keepPart.1 hBu).1
      refine ⟨fun x hx => mem_descendants.2
        ((Relation.ReflTransGen.single (mem_children.1 hu)).trans (hd.keep_below hu hBu hx)),
        ?_, hE.2.2⟩
      obtain ⟨l, hl⟩ := hE.2.1
      obtain ⟨hlB, hlL⟩ := Finset.mem_inter.1 hl
      exact ⟨l, Finset.mem_inter.2 ⟨hlB, mem_subtreeLeaves_of_child (mem_children.1 hu) hlL⟩⟩
  · rcases mem_joinCol.1 hB₁ with ⟨-, rfl⟩ | ⟨u₁, hu₁, hB₁u⟩ <;>
      rcases mem_joinCol.1 hB₂ with ⟨-, rfl⟩ | ⟨u₂, hu₂, hB₂u⟩
    · exact absurd rfl hne
    · exact hd.disjoint_merged_keep hu₂ hB₂u
    · exact (hd.disjoint_merged_keep hu₁ hB₁u).symm
    · exact hd.disjoint_keep hu₁ hu₂ hB₁u hB₂u hne
  · obtain ⟨u, hu, hau⟩ := exists_child_of_mem_subtreeLeaves hv ha
    have huK := mem_children.2 hu
    obtain ⟨B, hB, haB⟩ := (hd.ext u huK).2.2 a hau
    by_cases hk : u ∈ t ∧ u ∈ B
    · exact ⟨mergedClass v t τ, mem_joinCol.2 (Or.inl ⟨⟨u, hk.1⟩, rfl⟩),
        mem_mergedClass.2 (Or.inr ⟨u, hk.1, B, hB, hk.2, haB⟩)⟩
    · exact ⟨B, mem_joinCol.2 (Or.inr ⟨u, huK, mem_keepPart.2 ⟨hB, fun h1 h2 => hk ⟨h1, h2⟩⟩⟩),
        haB⟩
  · intro B hB S hS hL hvS hconn
    rcases mem_joinCol.1 hB with ⟨-, rfl⟩ | ⟨u, hu, hBu⟩
    · have hvS := hvS (mem_mergedClass.2 (Or.inl rfl))
      have hSr : Rooted T S v := rooted_of_connected_of_mem hconn hvS fun x hx => hMsub x (hS hx)
      intro x hx
      rcases mem_mergedClass.1 hx with rfl | ⟨u, hu, B, hB, huB, hxB⟩
      · exact hvS
      · have huc := hd.child hu
        have hE := hd.ext u (hd.sub hu)
        obtain ⟨l, hl⟩ := (hE.1 B hB).2.1
        obtain ⟨hlB, hlL⟩ := Finset.mem_inter.1 hl
        have hlS : l ∈ S := hL (Finset.mem_inter.2 ⟨mem_mergedClass.2
          (Or.inr ⟨u, hu, B, hB, huB, hlB⟩), mem_subtreeLeaves_of_child huc hlL⟩)
        have huS : u ∈ S := hSr.child_mem huc hlS (mem_subtreeLeaves.1 hlL).1
        have hsub := (hd.shared u hu).1.2 B hB (S ∩ descendants T u)
          (fun y hy => (hd.merged_below huc (hS (Finset.mem_inter.1 hy).1)
            (mem_descendants.1 (Finset.mem_inter.1 hy).2)).2 B hB huB)
          (fun y hy => by
            obtain ⟨hyB, hyL⟩ := Finset.mem_inter.1 hy
            exact Finset.mem_inter.2 ⟨hL (Finset.mem_inter.2 ⟨mem_mergedClass.2
              (Or.inr ⟨u, hu, B, hB, huB, hyB⟩), mem_subtreeLeaves_of_child huc hyL⟩),
              mem_descendants.2 (mem_subtreeLeaves.1 hyL).1⟩)
          (fun _ => Finset.mem_inter.2 ⟨huS, mem_descendants.2 .refl⟩)
          (connected_of_rooted (hSr.inter_desc huS))
        exact (Finset.mem_inter.1 (hsub hxB)).1
    · have hvB := hd.v_not_mem_keep hu hBu
      have hLu : B ∩ subtreeLeaves T u ⊆ S := fun y hy => hL (Finset.mem_inter.2
        ⟨(Finset.mem_inter.1 hy).1, mem_subtreeLeaves_of_child (mem_children.1 hu)
          (Finset.mem_inter.1 hy).2⟩)
      by_cases hut : u ∈ t
      · exact (hd.shared u hut).1.2 B (mem_keepPart.1 hBu).1 S hS hLu
          (fun h => absurd h ((mem_keepPart.1 hBu).2 hut)) hconn
      · exact (hd.unshared u hu hut).2 B (mem_keepPart.1 hBu).1 S hS hLu hconn
  · ext u
    rw [mem_shareSet]
    constructor
    · rintro ⟨hu, B, hB, hvB, huB⟩
      rcases mem_joinCol.1 hB with ⟨-, rfl⟩ | ⟨u', hu', hBu'⟩
      · rcases mem_mergedClass.1 huB with h | ⟨u'', hu'', B', hB', -, huB'⟩
        · exact absurd (h ▸ hu) (fun h' => not_rtg_of_child h' .refl)
        · have := child_eq_of_rtg (hd.child hu'') hu
            ((hd.ext u'' (hd.sub hu'')).subset hB' huB') .refl
          exact this ▸ hu''
      · exact absurd hvB (hd.v_not_mem_keep hu' hBu')
    · intro hut
      obtain ⟨B, hB, huB⟩ := (hd.shared u hut).2
      exact ⟨hd.child hut, mergedClass v t τ, mem_joinCol.2 (Or.inl ⟨⟨u, hut⟩, rfl⟩),
        mem_mergedClass.2 (Or.inl rfl), mem_mergedClass.2 (Or.inr ⟨u, hut, B, hB, huB, huB⟩)⟩

/-- Restricting the joined coloring to a child subtree recovers the coloring of that subtree. -/
private theorem JoinData.restrict_join {v : Fin n} {t : Finset (Fin n)} {τ : Fin n → Coloring n}
    (hd : JoinData T v t τ) {u : Fin n} (hu : u ∈ children T v) :
    restrictColoring (joinCol (children T v) v t τ) (descendants T u) = τ u := by
  have huc := mem_children.1 hu
  ext B'
  rw [mem_restrictColoring]
  constructor
  · rintro ⟨B, hB, rfl, hne⟩
    rcases mem_joinCol.1 hB with ⟨-, rfl⟩ | ⟨u', hu', hBu'⟩
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨hxM, hxu⟩ := Finset.mem_inter.1 hx
      have hut := (hd.merged_below huc hxM (mem_descendants.1 hxu)).1
      obtain ⟨B, hB, huB⟩ := (hd.shared u hut).2
      rw [hd.merged_inter hut hB huB]
      exact hB
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨hxB, hxu⟩ := Finset.mem_inter.1 hx
      have : u' = u := child_eq_of_rtg (mem_children.1 hu') huc (hd.keep_below hu' hBu' hxB)
        (mem_descendants.1 hxu)
      subst this
      rw [Finset.inter_eq_left.2 fun y hy => mem_descendants.2 (hd.keep_below hu hBu' hy)]
      exact (mem_keepPart.1 hBu').1
  · intro hB'
    by_cases hk : u ∈ t ∧ u ∈ B'
    · exact ⟨mergedClass v t τ, mem_joinCol.2 (Or.inl ⟨⟨u, hk.1⟩, rfl⟩),
        hd.merged_inter hk.1 hB' hk.2, (hd.ext u hu).nonempty hB'⟩
    · have hBk : B' ∈ keepPart t τ u := mem_keepPart.2 ⟨hB', fun h1 h2 => hk ⟨h1, h2⟩⟩
      exact ⟨B', mem_joinCol.2 (Or.inr ⟨u, hu, hBk⟩),
        Finset.inter_eq_left.2 fun y hy => mem_descendants.2 (hd.keep_below hu hBk hy),
        (hd.ext u hu).nonempty hB'⟩

/-- The number of classes of the joined coloring. -/
private theorem JoinData.card_join {v : Fin n} {t : Finset (Fin n)} {τ : Fin n → Coloring n}
    (hd : JoinData T v t τ) :
    (joinCol (children T v) v t τ).card =
      (if t = ∅ then 0 else 1) + ∑ u ∈ children T v, ((τ u).card - if u ∈ t then 1 else 0) := by
  have hdisj : ((children T v : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (keepPart t τ) := by
    intro u₁ hu₁ u₂ hu₂ hne
    refine Finset.disjoint_left.2 fun B hB₁ hB₂ => hne ?_
    exact hd.keep_eq_of_mem hu₁ hu₂ hB₁ hB₂
  have hkeep : ∀ u ∈ children T v,
      (keepPart t τ u).card = (τ u).card - if u ∈ t then 1 else 0 := by
    intro u hu
    unfold keepPart
    split_ifs with hut
    · have h1 : ((τ u).filter fun B => u ∈ B).card = 1 := by
        obtain ⟨B, hB, huB⟩ := (hd.shared u hut).2
        rw [Finset.card_eq_one]
        refine ⟨B, Finset.ext fun D => ?_⟩
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => (hd.ext u hu).eq_of_mem h.1 hB h.2 huB, fun h => h ▸ ⟨hB, huB⟩⟩
      have := Finset.card_filter_add_card_filter_not (s := τ u) (fun B => u ∈ B)
      omega
    · simp
  have hsum := Finset.card_biUnion hdisj
  rw [Finset.sum_congr rfl hkeep] at hsum
  unfold joinCol
  split_ifs with ht
  · simp [hsum]
  · rw [Finset.card_insert_of_notMem, hsum]
    · ring
    · intro hM
      obtain ⟨u, hu, hMu⟩ := Finset.mem_biUnion.1 hM
      exact hd.v_not_mem_keep hu hMu (mem_mergedClass.2 (Or.inl rfl))

end Join

/-! ### Splitting a coloring into colorings of the child subtrees -/

section Split

variable {n : ℕ} {T : RootedTree n}

/-- The restrictions of a coloring to the child subtrees of `v`. -/
private noncomputable def restrictAll (T : RootedTree n) (v : Fin n) (C : Coloring n) :
    Fin n → Coloring n :=
  fun u => if u ∈ children T v then restrictColoring C (descendants T u) else ∅

private theorem RootMin.joinData {v : Fin n} {C : Coloring n} (hC : RootMin T v C) :
    JoinData T v (shareSet T v C) (restrictAll T v C) where
  sub := fun _ hu => mem_children.2 (mem_shareSet.1 hu).1
  ext u hu := by
    rw [restrictAll, ite_eq_left hu]
    exact (hC.restrict (mem_children.1 hu)).1
  shared u hut := by
    obtain ⟨huc, B, hB, -, huB⟩ := mem_shareSet.1 hut
    rw [restrictAll, ite_eq_left (mem_children.2 huc)]
    have hu : u ∈ B ∩ descendants T u := Finset.mem_inter.2 ⟨huB, mem_descendants.2 .refl⟩
    exact ⟨hC.restrict huc, B ∩ descendants T u,
      mem_restrictColoring.2 ⟨B, hB, rfl, ⟨u, hu⟩⟩, hu⟩
  unshared u hu hut := by
    rw [restrictAll, ite_eq_left hu]
    exact hC.restrict_minimal (mem_children.1 hu) fun h =>
      hut (mem_shareSet.2 ⟨mem_children.1 hu, h⟩)

private theorem RootMin.keep_iff {v u : Fin n} {C : Coloring n} (hC : RootMin T v C)
    (hu : u ∈ children T v) {B' : Finset (Fin n)} :
    B' ∈ keepPart (shareSet T v C) (restrictAll T v C) u ↔
      B' ∈ C ∧ v ∉ B' ∧ ∀ x ∈ B', Relation.ReflTransGen (Child T) u x := by
  have huc := mem_children.1 hu
  rw [mem_keepPart, restrictAll, ite_eq_left hu, mem_restrictColoring]
  constructor
  · rintro ⟨⟨B, hB, rfl, hne⟩, hnot⟩
    have hvB : v ∉ B := by
      intro hvB
      obtain ⟨y, hy⟩ := hne
      have hub := (hC.1.rooted hB hvB).child_mem huc (Finset.mem_inter.1 hy).1
        (mem_descendants.1 (Finset.mem_inter.1 hy).2)
      exact hnot (mem_shareSet.2 ⟨huc, B, hB, hvB, hub⟩)
        (Finset.mem_inter.2 ⟨hub, mem_descendants.2 .refl⟩)
    have heq := hC.1.inter_eq_of_not_mem huc hB hvB hne
    rw [heq]
    exact ⟨hB, hvB, fun x hx => mem_descendants.1 (Finset.inter_eq_left.1 heq hx)⟩
  · rintro ⟨hB, hvB, hbelow⟩
    have heq : B' ∩ descendants T u = B' :=
      Finset.inter_eq_left.2 fun x hx => mem_descendants.2 (hbelow x hx)
    refine ⟨⟨B', hB, heq, hC.1.nonempty hB⟩, fun hut huB => ?_⟩
    obtain ⟨-, B1, hB1, hvB1, huB1⟩ := mem_shareSet.1 hut
    exact hvB (hC.1.eq_of_mem hB1 hB huB1 huB ▸ hvB1)

private theorem RootMin.merged_eq {v : Fin n} {C : Coloring n} (hC : RootMin T v C)
    {Bv : Finset (Fin n)} (hBv : Bv ∈ C) (hvBv : v ∈ Bv) :
    mergedClass v (shareSet T v C) (restrictAll T v C) = Bv := by
  ext x
  rw [mem_mergedClass]
  constructor
  · rintro (rfl | ⟨u, hut, B', hB', huB', hxB'⟩)
    · exact hvBv
    · obtain ⟨huc, B1, hB1, hvB1, huB1⟩ := mem_shareSet.1 hut
      rw [restrictAll, ite_eq_left (mem_children.2 huc), mem_restrictColoring] at hB'
      obtain ⟨B, hB, rfl, -⟩ := hB'
      have h1 : B1 = Bv := hC.1.eq_of_mem hB1 hBv hvB1 hvBv
      have h2 : B = B1 := hC.1.eq_of_mem hB hB1 (Finset.mem_inter.1 huB').1 huB1
      rw [← h1, ← h2]
      exact (Finset.mem_inter.1 hxB').1
  · intro hx
    rcases rtg_child_cases (hC.1.subset hBv hx) with rfl | ⟨u, huc, hux⟩
    · exact Or.inl rfl
    · have hub := (hC.1.rooted hBv hvBv).child_mem huc hx hux
      have hxu : x ∈ Bv ∩ descendants T u := Finset.mem_inter.2 ⟨hx, mem_descendants.2 hux⟩
      refine Or.inr ⟨u, mem_shareSet.2 ⟨huc, Bv, hBv, hvBv, hub⟩, Bv ∩ descendants T u, ?_,
        Finset.mem_inter.2 ⟨hub, mem_descendants.2 .refl⟩, hxu⟩
      rw [restrictAll, ite_eq_left (mem_children.2 huc), mem_restrictColoring]
      exact ⟨Bv, hBv, rfl, ⟨x, hxu⟩⟩

/-- A root-minimal coloring is the join of its restrictions to the child subtrees. -/
private theorem RootMin.join_restrict {v : Fin n} {C : Coloring n} (hC : RootMin T v C)
    (hv : (children T v).Nonempty) :
    joinCol (children T v) v (shareSet T v C) (restrictAll T v C) = C := by
  ext B
  rw [mem_joinCol]
  constructor
  · rintro (⟨⟨u, hut⟩, rfl⟩ | ⟨u, hu, hBu⟩)
    · obtain ⟨-, Bv, hBv, hvBv, -⟩ := mem_shareSet.1 hut
      rw [hC.merged_eq hBv hvBv]
      exact hBv
    · exact ((hC.keep_iff hu).1 hBu).1
  · intro hB
    by_cases hvB : v ∈ B
    · obtain ⟨u, huc, hub⟩ := hC.1.exists_child_mem hv hB hvB
      exact Or.inl ⟨⟨u, mem_shareSet.2 ⟨huc, B, hB, hvB, hub⟩⟩, (hC.merged_eq hB hvB).symm⟩
    · obtain ⟨u, huc, hbelow⟩ := hC.1.below_child hB hvB
      exact Or.inr ⟨u, mem_children.2 huc,
        (hC.keep_iff (mem_children.2 huc)).2 ⟨hB, hvB, hbelow⟩⟩

end Split

/-! ### Generating polynomials of sets of colorings -/

section Poly

open Polynomial

variable {n : ℕ} {T : RootedTree n}

/-- The generating polynomial of a set of colorings by number of classes. -/
private noncomputable def cpoly (S : Finset (Coloring n)) : ℕ[X] := ∑ C ∈ S, X ^ C.card

/-- The same with one class fewer. -/
private noncomputable def cpolyD (S : Finset (Coloring n)) : ℕ[X] := ∑ C ∈ S, X ^ (C.card - 1)

open Classical in
private noncomputable def minSet (T : RootedTree n) (v : Fin n) : Finset (Coloring n) :=
  Finset.univ.filter (IsMinimal T v)

open Classical in
private noncomputable def colSet (T : RootedTree n) (v : Fin n) : Finset (Coloring n) :=
  Finset.univ.filter fun C => RootMin T v C ∧ ∃ B ∈ C, v ∈ B

open Classical in
private noncomputable def tgtSet (T : RootedTree n) (v : Fin n) (t : Finset (Fin n)) :
    Finset (Coloring n) :=
  Finset.univ.filter fun C => RootMin T v C ∧ shareSet T v C = t

private theorem mem_minSet {v : Fin n} {C : Coloring n} : C ∈ minSet T v ↔ IsMinimal T v C := by
  simp [minSet]

private theorem mem_colSet {v : Fin n} {C : Coloring n} :
    C ∈ colSet T v ↔ RootMin T v C ∧ ∃ B ∈ C, v ∈ B := by
  simp [colSet]

private theorem mem_tgtSet {v : Fin n} {t : Finset (Fin n)} {C : Coloring n} :
    C ∈ tgtSet T v t ↔ RootMin T v C ∧ shareSet T v C = t := by
  simp [tgtSet]

/-- The product formula for colorings at `v` whose color is shared exactly with `t`. -/
private theorem cpoly_tgtSet {v : Fin n} (hv : (children T v).Nonempty) {t : Finset (Fin n)}
    (ht : t ⊆ children T v) :
    cpoly (tgtSet T v t) = (if t = ∅ then 1 else X) *
      ∏ u ∈ children T v, (if u ∈ t then cpolyD (colSet T u) else cpoly (minSet T u)) := by
  classical
  set K := children T v with hK
  let A : Fin n → Finset (Coloring n) := fun u =>
    if u ∈ K then (if u ∈ t then colSet T u else minSet T u) else {∅}
  let w : Fin n → Coloring n → ℕ[X] := fun u c =>
    if u ∈ K then X ^ (c.card - if u ∈ t then 1 else 0) else 1
  have hdata : ∀ τ ∈ Fintype.piFinset A, JoinData T v t τ := by
    intro τ hτ
    rw [Fintype.mem_piFinset] at hτ
    have hτ' : ∀ u ∈ K, τ u ∈ (if u ∈ t then colSet T u else minSet T u) := by
      intro u hu
      have := hτ u
      simp only [A, hu, ↓reduceIte] at this
      exact this
    refine ⟨ht, fun u hu => ?_, fun u hut => ?_, fun u hu hut => ?_⟩
    · have := hτ' u hu
      split_ifs at this with hut
      · exact (mem_colSet.1 this).1.1
      · exact (mem_minSet.1 this).1
    · have := hτ' u (ht hut)
      simp only [hut, ↓reduceIte] at this
      exact mem_colSet.1 this
    · have := hτ' u hu
      simp only [hut, ↓reduceIte] at this
      exact mem_minSet.1 this
  have hzero : ∀ τ ∈ Fintype.piFinset A, ∀ u ∉ K, τ u = ∅ := by
    intro τ hτ u hu
    have := Fintype.mem_piFinset.1 hτ u
    simp only [A, hu, ↓reduceIte, Finset.mem_singleton] at this
    exact this
  have hprod : ∀ τ : Fin n → Coloring n, ∏ u, w u (τ u) =
      X ^ (∑ u ∈ K, ((τ u).card - if u ∈ t then 1 else 0)) := by
    intro τ
    simp only [w]
    rw [Fintype.prod_ite_mem, Finset.prod_pow_eq_pow_sum]
  have step1 : cpoly (tgtSet T v t) =
      ∑ τ ∈ Fintype.piFinset A, (if t = ∅ then 1 else X) * ∏ u, w u (τ u) := by
    unfold cpoly
    refine Finset.sum_nbij' (restrictAll T v) (joinCol K v t) ?_ ?_ ?_ ?_ ?_
    · intro C hC
      obtain ⟨hC', hts⟩ := mem_tgtSet.1 hC
      have hd := hC'.joinData
      rw [hts] at hd
      rw [Fintype.mem_piFinset]
      intro u
      by_cases hu : u ∈ K
      · simp only [A, hu, ↓reduceIte]
        split_ifs with hut
        · exact mem_colSet.2 (hd.shared u hut)
        · exact mem_minSet.2 (hd.unshared u hu hut)
      · simp only [A, restrictAll, ← hK]
        simp only [hu, ↓reduceIte]
        exact Finset.mem_singleton_self _
    · intro τ hτ
      exact mem_tgtSet.2 ((hdata τ hτ).rootMin hv)
    · intro C hC
      obtain ⟨hC', hts⟩ := mem_tgtSet.1 hC
      rw [← hts]
      exact hC'.join_restrict hv
    · intro τ hτ
      funext u
      by_cases hu : u ∈ K
      · simp only [restrictAll, ← hK]
        simp only [hu, ↓reduceIte]
        exact (hdata τ hτ).restrict_join hu
      · simp only [restrictAll, ← hK]
        simp only [hu, ↓reduceIte]
        exact (hzero τ hτ u hu).symm
    · intro C hC
      obtain ⟨hC', hts⟩ := mem_tgtSet.1 hC
      have hd := hC'.joinData
      rw [hts] at hd
      have hj := hC'.join_restrict hv
      rw [hts] at hj
      rw [hprod, ← hj, hd.card_join, hj, pow_add]
      congr 1
      split_ifs <;> simp
  rw [step1, ← Finset.mul_sum, ← Finset.prod_univ_sum]
  congr 1
  rw [← Fintype.prod_ite_mem K]
  refine Finset.prod_congr rfl fun u _ => ?_
  by_cases hu : u ∈ K
  · simp only [A, w, hu, ↓reduceIte]
    split_ifs with hut
    · simp [cpolyD]
    · simp [cpoly]
  · simp [A, w, hu]

end Poly

/-! ### Classifying extensions by how the vertex is colored -/

section Classify

variable {n : ℕ} {T : RootedTree n}

private theorem IsExtension.card_le {v : Fin n} {C : Coloring n} (h : IsExtension T v C) :
    C.card ≤ (subtreeLeaves T v).card := by
  have hdisj : (C : Set (Finset (Fin n))).PairwiseDisjoint fun B => B ∩ subtreeLeaves T v := by
    intro B hB D hD hne
    exact (h.2.1 B hB D hD hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have h1 := Finset.card_biUnion hdisj
  have h2 : (C.biUnion fun B => B ∩ subtreeLeaves T v) ⊆ subtreeLeaves T v :=
    Finset.biUnion_subset.2 fun _ _ => Finset.inter_subset_right
  have h3 : C.card ≤ ∑ B ∈ C, (B ∩ subtreeLeaves T v).card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun B hB => Finset.card_pos.2 (h.1 B hB).2.1
  have := Finset.card_le_card h2
  omega

private theorem IsExtension.card_pos {v : Fin n} {C : Coloring n} (h : IsExtension T v C) :
    0 < C.card := by
  obtain ⟨a, ha⟩ := subtreeLeaves_nonempty (T := T) v
  obtain ⟨B, hB, -⟩ := h.2.2 a ha
  exact Finset.card_pos.2 ⟨B, hB⟩

private theorem IsExtension.colored_of_leaf {v : Fin n} {C : Coloring n} (h : IsExtension T v C)
    (hv : children T v = ∅) : ∃ B ∈ C, v ∈ B :=
  h.2.2 v (mem_subtreeLeaves.2 ⟨.refl, hv⟩)

private theorem RootMin.isMinimal_of_leaf {v : Fin n} {C : Coloring n} (hC : RootMin T v C)
    (hv : children T v = ∅) : IsMinimal T v C :=
  ⟨hC.1, fun B hB S hS hL hc => hC.2 B hB S hS hL
    (fun hvB => hL (Finset.mem_inter.2 ⟨hvB, mem_subtreeLeaves.2 ⟨.refl, hv⟩⟩)) hc⟩

private theorem RootMin.isMinimal_of_uncolored {v : Fin n} {C : Coloring n} (hC : RootMin T v C)
    (hv : ∀ B ∈ C, v ∉ B) : IsMinimal T v C :=
  ⟨hC.1, fun B hB S hS hL hc => hC.2 B hB S hS hL (fun h => absurd h (hv B hB)) hc⟩

/-- In a minimal extension, a colored internal vertex shares its color with two children. -/
private theorem IsMinimal.two_le {v : Fin n} {C : Coloring n} (hC : IsMinimal T v C)
    (hv : (children T v).Nonempty) {B : Finset (Fin n)} (hB : B ∈ C) (hvB : v ∈ B) :
    2 ≤ (children T v ∩ B).card := by
  by_contra hlt
  obtain ⟨u, hu, huB⟩ := hC.1.exists_child_mem hv hB hvB
  have huK : u ∈ children T v ∩ B := Finset.mem_inter.2 ⟨mem_children.2 hu, huB⟩
  have hone : children T v ∩ B = {u} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨huK, fun c hc => ?_⟩
    by_contra hcu
    have : 1 < (children T v ∩ B).card := Finset.one_lt_card.2 ⟨c, hc, u, huK, hcu⟩
    omega
  have hR := hC.1.rooted hB hvB
  have hsub := hC.2 B hB (B ∩ descendants T u) Finset.inter_subset_left
    (fun x hx => by
      obtain ⟨hxB, hxL⟩ := Finset.mem_inter.1 hx
      obtain ⟨c, hc, hxc⟩ := exists_child_of_mem_subtreeLeaves hv hxL
      have hcB : c ∈ B := hR.child_mem hc hxB (mem_subtreeLeaves.1 hxc).1
      have : c ∈ children T v ∩ B := Finset.mem_inter.2 ⟨mem_children.2 hc, hcB⟩
      rw [hone, Finset.mem_singleton] at this
      subst this
      exact Finset.mem_inter.2 ⟨hxB, mem_descendants.2 (mem_subtreeLeaves.1 hxc).1⟩)
    (connected_of_rooted (hR.inter_desc huB))
  exact not_rtg_of_child hu (mem_descendants.1 (Finset.mem_inter.1 (hsub hvB)).2)

/-- A root-minimal extension in which the vertex shares its color with two children is
minimal. -/
private theorem RootMin.isMinimal_of_two_le {v : Fin n} {C : Coloring n} (hC : RootMin T v C)
    {B : Finset (Fin n)} (hB : B ∈ C) (hvB : v ∈ B) (h2 : 2 ≤ (children T v ∩ B).card) :
    IsMinimal T v C := by
  refine ⟨hC.1, fun D hD S hS hL hconn => hC.2 D hD S hS hL (fun hvD => ?_) hconn⟩
  have hDB : D = B := hC.1.eq_of_mem hD hB hvD hvB
  subst hDB
  obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.1 h2
  obtain ⟨hc₁K, hc₁B⟩ := Finset.mem_inter.1 hc₁
  obtain ⟨hc₂K, hc₂B⟩ := Finset.mem_inter.1 hc₂
  have hleaf : ∀ c, Child T v c → c ∈ D → ∃ l ∈ S, Relation.ReflTransGen (Child T) c l := by
    intro c hc hcD
    have hmem : D ∩ descendants T c ∈ restrictColoring C (descendants T c) :=
      mem_restrictColoring.2 ⟨D, hD, rfl, ⟨c, Finset.mem_inter.2 ⟨hcD, mem_descendants.2 .refl⟩⟩⟩
    obtain ⟨l, hl⟩ := ((hC.restrict hc).1.1 _ hmem).2.1
    obtain ⟨hlD, hlL⟩ := Finset.mem_inter.1 hl
    obtain ⟨hlD, hlc⟩ := Finset.mem_inter.1 hlD
    exact ⟨l, hL (Finset.mem_inter.2 ⟨hlD, mem_subtreeLeaves_of_child hc hlL⟩),
      mem_descendants.1 hlc⟩
  obtain ⟨l₁, hl₁S, hl₁⟩ := hleaf c₁ (mem_children.1 hc₁K) hc₁B
  obtain ⟨l₂, hl₂S, hl₂⟩ := hleaf c₂ (mem_children.1 hc₂K) hc₂B
  obtain ⟨t, ht⟩ := rooted_of_connected hconn ⟨l₁, hl₁S⟩
  rcases rtg_child_cases (hC.1.subset hD (hS ht.1)) with htv | ⟨c, hc, hct⟩
  · exact htv ▸ ht.1
  · exfalso
    have e1 := child_eq_of_rtg hc (mem_children.1 hc₁K) (hct.trans (ht.2.1 l₁ hl₁S)) hl₁
    have e2 := child_eq_of_rtg hc (mem_children.1 hc₂K) (hct.trans (ht.2.1 l₂ hl₂S)) hl₂
    exact hne (e1.symm.trans e2)

private theorem IsExtension.shareSet_eq {v : Fin n} {C : Coloring n} (h : IsExtension T v C)
    {B : Finset (Fin n)} (hB : B ∈ C) (hvB : v ∈ B) : shareSet T v C = children T v ∩ B := by
  ext u
  rw [mem_shareSet, Finset.mem_inter, mem_children]
  constructor
  · rintro ⟨hu, D, hD, hvD, huD⟩
    exact ⟨hu, h.eq_of_mem hD hB hvD hvB ▸ huD⟩
  · rintro ⟨hu, huB⟩
    exact ⟨hu, B, hB, hvB, huB⟩

private theorem shareSet_eq_empty {v : Fin n} {C : Coloring n} (h : ∀ B ∈ C, v ∉ B) :
    shareSet T v C = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun u hu => ?_
  obtain ⟨-, B, hB, hvB, -⟩ := mem_shareSet.1 hu
  exact h B hB hvB

private theorem IsExtension.shareSet_nonempty_iff {v : Fin n} {C : Coloring n}
    (h : IsExtension T v C) (hv : (children T v).Nonempty) :
    (shareSet T v C).Nonempty ↔ ∃ B ∈ C, v ∈ B := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨-, B, hB, hvB, -⟩ := mem_shareSet.1 hu
    exact ⟨B, hB, hvB⟩
  · rintro ⟨B, hB, hvB⟩
    obtain ⟨u, hu, huB⟩ := h.exists_child_mem hv hB hvB
    exact ⟨u, mem_shareSet.2 ⟨hu, B, hB, hvB, huB⟩⟩

end Classify

/-! ### The three kinds of colorings as sets -/

section Sets

open Polynomial

variable {n : ℕ} {T : RootedTree n}

open Classical in
private noncomputable def fSet (T : RootedTree n) (v : Fin n) : Finset (Coloring n) :=
  Finset.univ.filter fun C => IsMinimal T v C ∧
    (children T v = ∅ ∨ ∃ j, 2 ≤ j ∧ SharesChildren T v C j)

open Classical in
private noncomputable def gSet (T : RootedTree n) (v : Fin n) : Finset (Coloring n) :=
  Finset.univ.filter fun C => IsSemiminimal T v C ∧ SharesChildren T v C 1

open Classical in
private noncomputable def hSet (T : RootedTree n) (v : Fin n) : Finset (Coloring n) :=
  Finset.univ.filter fun C => IsMinimal T v C ∧ ∀ B ∈ C, v ∉ B

private theorem mem_fSet {v : Fin n} {C : Coloring n} : C ∈ fSet T v ↔ IsMinimal T v C ∧
    (children T v = ∅ ∨ ∃ j, 2 ≤ j ∧ SharesChildren T v C j) := by
  simp [fSet]

private theorem mem_gSet {v : Fin n} {C : Coloring n} :
    C ∈ gSet T v ↔ IsSemiminimal T v C ∧ SharesChildren T v C 1 := by
  simp [gSet]

private theorem mem_hSet {v : Fin n} {C : Coloring n} :
    C ∈ hSet T v ↔ IsMinimal T v C ∧ ∀ B ∈ C, v ∉ B := by
  simp [hSet]

/-- A minimal extension either colors `v` (first kind) or not (third kind). -/
private theorem minSet_eq (v : Fin n) :
    minSet T v = fSet T v ∪ hSet T v ∧ Disjoint (fSet T v) (hSet T v) := by
  refine ⟨Finset.ext fun C => ?_, Finset.disjoint_left.2 fun C hf hh => ?_⟩
  · rw [Finset.mem_union, mem_minSet, mem_fSet, mem_hSet]
    constructor
    · intro hC
      by_cases hcol : ∃ B ∈ C, v ∈ B
      · refine Or.inl ⟨hC, ?_⟩
        rcases (children T v).eq_empty_or_nonempty with hv | hv
        · exact Or.inl hv
        · obtain ⟨B, hB, hvB⟩ := hcol
          exact Or.inr ⟨_, hC.two_le hv hB hvB, B, hB, hvB, rfl⟩
      · exact Or.inr ⟨hC, fun B hB hvB => hcol ⟨B, hB, hvB⟩⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1
  · obtain ⟨hC, hk⟩ := mem_fSet.1 hf
    obtain ⟨-, hnot⟩ := mem_hSet.1 hh
    rcases hk with hv | ⟨j, -, B, hB, hvB, -⟩
    · obtain ⟨B, hB, hvB⟩ := hC.1.colored_of_leaf hv
      exact hnot B hB hvB
    · exact hnot B hB hvB

/-- A root-minimal extension coloring `v` is of the first or the second kind. -/
private theorem colSet_eq (hsemi : ∀ v C, IsSemiminimal T v C ↔ RootMin T v C) (v : Fin n) :
    colSet T v = fSet T v ∪ gSet T v ∧ Disjoint (fSet T v) (gSet T v) := by
  refine ⟨Finset.ext fun C => ?_, Finset.disjoint_left.2 fun C hf hg => ?_⟩
  · rw [Finset.mem_union, mem_colSet, mem_fSet, mem_gSet, hsemi]
    constructor
    · rintro ⟨hC, B, hB, hvB⟩
      rcases (children T v).eq_empty_or_nonempty with hv | hv
      · exact Or.inl ⟨hC.isMinimal_of_leaf hv, Or.inl hv⟩
      · obtain ⟨u, hu, huB⟩ := hC.1.exists_child_mem hv hB hvB
        have h1 : 1 ≤ (children T v ∩ B).card :=
          Finset.card_pos.2 ⟨u, Finset.mem_inter.2 ⟨mem_children.2 hu, huB⟩⟩
        rcases Nat.lt_or_ge 1 (children T v ∩ B).card with h2 | h2
        · exact Or.inl ⟨hC.isMinimal_of_two_le hB hvB h2, Or.inr ⟨_, h2, B, hB, hvB, rfl⟩⟩
        · exact Or.inr ⟨hC, B, hB, hvB, by omega⟩
    · rintro (⟨hC, hk⟩ | ⟨hC, B, hB, hvB, -⟩)
      · refine ⟨hC.rootMin, ?_⟩
        rcases hk with hv | ⟨j, -, B, hB, hvB, -⟩
        · exact hC.1.colored_of_leaf hv
        · exact ⟨B, hB, hvB⟩
      · exact ⟨hC, B, hB, hvB⟩
  · obtain ⟨hC, hk⟩ := mem_fSet.1 hf
    obtain ⟨-, B, hB, hvB, h1⟩ := mem_gSet.1 hg
    rcases hk with hv | ⟨j, hj, D, hD, hvD, hD2⟩
    · rw [hv, Finset.empty_inter, Finset.card_empty] at h1
      exact absurd h1 (by decide)
    · rw [hC.1.eq_of_mem hD hB hvD hvB] at hD2
      omega

private theorem hSet_eq {v : Fin n} (hv : (children T v).Nonempty) : hSet T v = tgtSet T v ∅ := by
  ext C
  rw [mem_hSet, mem_tgtSet]
  constructor
  · rintro ⟨hC, hnot⟩
    exact ⟨hC.rootMin, shareSet_eq_empty hnot⟩
  · rintro ⟨hC, hs⟩
    have hnot : ∀ B ∈ C, v ∉ B := fun B hB hvB => by
      have := (hC.1.shareSet_nonempty_iff hv).2 ⟨B, hB, hvB⟩
      rw [hs] at this
      exact Finset.not_nonempty_empty this
    exact ⟨hC.isMinimal_of_uncolored hnot, hnot⟩

private theorem gSet_eq (hsemi : ∀ v C, IsSemiminimal T v C ↔ RootMin T v C) {v : Fin n}
    (hv : (children T v).Nonempty) :
    gSet T v = (children T v).biUnion fun u => tgtSet T v {u} := by
  ext C
  rw [mem_gSet, hsemi, Finset.mem_biUnion]
  constructor
  · rintro ⟨hC, B, hB, hvB, h1⟩
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1 h1
    have hs := hC.1.shareSet_eq hB hvB
    rw [hu] at hs
    exact ⟨u, Finset.mem_of_subset Finset.inter_subset_left (hu ▸ Finset.mem_singleton_self u),
      mem_tgtSet.2 ⟨hC, hs⟩⟩
  · rintro ⟨u, -, hC⟩
    obtain ⟨hC, hs⟩ := mem_tgtSet.1 hC
    obtain ⟨B, hB, hvB⟩ := (hC.1.shareSet_nonempty_iff hv).1 (hs ▸ Finset.singleton_nonempty u)
    refine ⟨hC, B, hB, hvB, ?_⟩
    rw [← hC.1.shareSet_eq hB hvB, hs, Finset.card_singleton]

private theorem colSet_eq_biUnion {v : Fin n} (hv : (children T v).Nonempty) :
    colSet T v = ((children T v).powerset.erase ∅).biUnion (tgtSet T v) := by
  ext C
  rw [mem_colSet, Finset.mem_biUnion]
  constructor
  · rintro ⟨hC, hcol⟩
    refine ⟨shareSet T v C, Finset.mem_erase.2 ⟨?_, Finset.mem_powerset.2 ?_⟩,
      mem_tgtSet.2 ⟨hC, rfl⟩⟩
    · exact Finset.nonempty_iff_ne_empty.1 ((hC.1.shareSet_nonempty_iff hv).2 hcol)
    · exact fun u hu => mem_children.2 (mem_shareSet.1 hu).1
  · rintro ⟨t, ht, hCt⟩
    obtain ⟨hC, hs⟩ := mem_tgtSet.1 hCt
    rw [← hs] at ht
    exact ⟨hC, (hC.1.shareSet_nonempty_iff hv).1
      (Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 ht).1)⟩

private theorem tgtSet_disjoint {v : Fin n} {t t' : Finset (Fin n)} (h : t ≠ t') :
    Disjoint (tgtSet T v t) (tgtSet T v t') := by
  refine Finset.disjoint_left.2 fun C h1 h2 => h ?_
  rw [← (mem_tgtSet.1 h1).2, (mem_tgtSet.1 h2).2]

end Sets

/-! ### Generating polynomials and the recurrences -/

section Recurrence

open Polynomial

variable {n : ℕ} {T : RootedTree n}

private theorem natCard_eq {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    Nat.card {x // p x} = (Finset.univ.filter p).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem coeff_cpoly (S : Finset (Coloring n)) (m : ℕ) :
    (cpoly S).coeff m = (S.filter fun C => C.card = m).card := by
  rw [cpoly, Polynomial.finsetSum_coeff, Finset.card_filter]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> omega

private theorem coeff_cpolyD (S : Finset (Coloring n)) (m : ℕ) :
    (cpolyD S).coeff m = (S.filter fun C => C.card - 1 = m).card := by
  rw [cpolyD, Polynomial.finsetSum_coeff, Finset.card_filter]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> omega

private theorem coeff_genPoly (v : Fin n) (a : ℕ → ℕ) (m : ℕ) :
    (generatingPolynomial T v a).coeff m =
      if m ∈ Finset.range ((subtreeLeaves T v).card + 1) then a m else 0 := by
  rw [generatingPolynomial, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

private theorem count_eq_zero {v : Fin n} (p : Coloring n → Prop)
    (hp : ∀ C, p C → IsExtension T v C) {k : ℕ}
    (hk : k ∉ Finset.range ((subtreeLeaves T v).card + 1)) :
    Nat.card {C : Coloring n // C.card = k ∧ p C} = 0 := by
  rw [Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨C, hC, hpC⟩ => hk ?_⟩
  have := (hp C hpC).card_le
  rw [Finset.mem_range]
  omega

private theorem count_zero {v : Fin n} (p : Coloring n → Prop)
    (hp : ∀ C, p C → IsExtension T v C) : Nat.card {C : Coloring n // C.card = 0 ∧ p C} = 0 := by
  rw [Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨C, hC, hpC⟩ => by have := (hp C hpC).card_pos; omega⟩

private theorem coeff_count {v : Fin n} (p : Coloring n → Prop)
    (hp : ∀ C, p C → IsExtension T v C) (k : ℕ) :
    (generatingPolynomial T v fun k => Nat.card {C : Coloring n // C.card = k ∧ p C}).coeff k =
      Nat.card {C : Coloring n // C.card = k ∧ p C} := by
  rw [coeff_genPoly]
  split_ifs with hk
  · rfl
  · exact (count_eq_zero p hp hk).symm

private theorem genPoly_eq {v : Fin n} (p : Coloring n → Prop) [DecidablePred p]
    (hp : ∀ C, p C → IsExtension T v C) :
    generatingPolynomial T v (fun k => Nat.card {C : Coloring n // C.card = k ∧ p C}) =
      cpoly (Finset.univ.filter p) := by
  ext m
  rw [coeff_count p hp, coeff_cpoly, natCard_eq, Finset.filter_filter]
  congr 1
  ext C
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm

private theorem F_eq (v : Fin n) : F T v = cpoly (fSet T v) := by
  classical
  exact genPoly_eq (v := v) _ fun _ h => h.1.1

private theorem G_eq (v : Fin n) : G T v = cpoly (gSet T v) := by
  classical
  exact genPoly_eq (v := v) _ fun _ h => h.1.1

private theorem H_eq (v : Fin n) : H T v = cpoly (hSet T v) := by
  classical
  exact genPoly_eq (v := v) _ fun _ h => h.1.1

private theorem cpoly_union {S S' : Finset (Coloring n)} (h : Disjoint S S') :
    cpoly (S ∪ S') = cpoly S + cpoly S' :=
  Finset.sum_union h

private theorem minSet_poly (v : Fin n) : cpoly (minSet T v) = F T v + H T v := by
  rw [(minSet_eq v).1, cpoly_union (minSet_eq v).2, F_eq, H_eq]

private theorem colSet_poly (hsemi : ∀ v C, IsSemiminimal T v C ↔ RootMin T v C) (v : Fin n) :
    cpoly (colSet T v) = F T v + G T v := by
  rw [(colSet_eq hsemi v).1, cpoly_union (colSet_eq hsemi v).2, F_eq, G_eq]

private theorem X_mul_cpolyD_colSet (v : Fin n) :
    X * cpolyD (colSet T v) = cpoly (colSet T v) := by
  rw [cpolyD, cpoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C hC => ?_
  have := (mem_colSet.1 hC).1.1.card_pos
  rw [← pow_succ']
  congr 1
  omega

private theorem divX_cpoly_colSet (v : Fin n) :
    divX (cpoly (colSet T v)) = cpolyD (colSet T v) := by
  ext m
  rw [coeff_divX, coeff_cpoly, coeff_cpolyD]
  congr 1
  refine Finset.filter_congr fun C hC => ?_
  have := (mem_colSet.1 hC).1.1.card_pos
  omega

/-- The product over the children, split according to the children in `t`. -/
private theorem prod_ite_eq {K t : Finset (Fin n)} (ht : t ⊆ K) (f g : Fin n → ℕ[X]) :
    ∏ u ∈ K, (if u ∈ t then f u else g u) = (∏ u ∈ t, f u) * ∏ u ∈ K \ t, g u := by
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 ht,
    Finset.filter_notMem_eq_sdiff]

private theorem H_rec {v : Fin n} (hv : 2 ≤ (children T v).card) :
    H T v = ∏ u ∈ children T v, (F T u + H T u) := by
  have hne : (children T v).Nonempty := Finset.card_pos.1 (by omega)
  rw [H_eq, hSet_eq hne, cpoly_tgtSet hne (Finset.empty_subset _), ite_eq_left rfl, one_mul]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [ite_eq_right (Finset.notMem_empty u), minSet_poly]

private theorem G_rec (hsemi : ∀ v C, IsSemiminimal T v C ↔ RootMin T v C) {v : Fin n}
    (hv : 2 ≤ (children T v).card) :
    G T v = ∑ u ∈ children T v,
      (F T u + G T u) * ∏ w ∈ (children T v).erase u, (F T w + H T w) := by
  have hne : (children T v).Nonempty := Finset.card_pos.1 (by omega)
  rw [G_eq, gSet_eq hsemi hne, cpoly, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun u hu => ?_
    have := cpoly_tgtSet hne (Finset.singleton_subset_iff.2 hu)
    rw [cpoly] at this
    rw [this, ite_eq_right (Finset.singleton_ne_empty u), ← Finset.mul_prod_erase _ _ hu,
      ite_eq_left (Finset.mem_singleton_self u), ← mul_assoc, X_mul_cpolyD_colSet,
      colSet_poly hsemi]
    congr 1
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [ite_eq_right (fun h => (Finset.mem_erase.1 hw).1 (Finset.mem_singleton.1 h)), minSet_poly]
  · intro u _ u' _ hne'
    exact tgtSet_disjoint fun h => hne' (Finset.singleton_injective h)

private theorem F_rec (hsemi : ∀ v C, IsSemiminimal T v C ↔ RootMin T v C) {v : Fin n}
    (hv : 2 ≤ (children T v).card) :
    F T v + X * H T v + G T v =
      X * ∏ u ∈ children T v, (F T u + H T u + (F T u + G T u).divX) := by
  have hne : (children T v).Nonempty := Finset.card_pos.1 (by omega)
  set K := children T v with hK
  have hterm : ∀ t ∈ K.powerset,
      X * ((∏ u ∈ t, cpolyD (colSet T u)) * ∏ u ∈ K \ t, cpoly (minSet T u)) =
        if t = ∅ then X * H T v else cpoly (tgtSet T v t) := by
    intro t ht
    have ht' := Finset.mem_powerset.1 ht
    rw [← prod_ite_eq ht']
    split_ifs with h0
    · subst h0
      rw [H_eq, hSet_eq hne, cpoly_tgtSet hne ht', ite_eq_left rfl, one_mul]
    · rw [cpoly_tgtSet hne ht', ite_eq_right h0]
  have hsum : ∑ t ∈ K.powerset.erase ∅, cpoly (tgtSet T v t) = F T v + G T v := by
    rw [← colSet_poly hsemi, colSet_eq_biUnion hne, cpoly, Finset.sum_biUnion]
    · rfl
    · intro t _ t' _ h
      exact tgtSet_disjoint h
  have hprod : ∏ u ∈ K, (F T u + H T u + (F T u + G T u).divX) =
      ∏ u ∈ K, (cpolyD (colSet T u) + cpoly (minSet T u)) := by
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [← minSet_poly, ← colSet_poly hsemi, divX_cpoly_colSet, add_comm]
  rw [hprod, Finset.prod_add, Finset.mul_sum, Finset.sum_congr rfl hterm,
    ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset K), ite_eq_left rfl]
  rw [Finset.sum_congr rfl fun t ht => ite_eq_right (Finset.mem_erase.1 ht).1, hsum]
  ring

end Recurrence

/-! ### Transport along an embedding of a pendant subtree -/

section Transport

variable {n m : ℕ} {T : RootedTree n} {U : RootedTree m} {v : Fin n} {w : Fin m}
  {e : Fin n ↪ Fin m}

/-- An embedding of the subtree of `T` at `v` onto the subtree of `U` at `w`. -/
private structure PendantEmb (T : RootedTree n) (v : Fin n) (U : RootedTree m) (w : Fin m)
    (e : Fin n ↪ Fin m) : Prop where
  root : e v = w
  image : (descendants T v).image e = descendants U w
  adj : ∀ a ∈ descendants T v, ∀ b ∈ descendants T v, U.graph.Adj (e a) (e b) ↔ T.graph.Adj a b

private theorem PendantEmb.mem {h : PendantEmb T v U w e} {a : Fin n}
    (ha : Relation.ReflTransGen (Child T) v a) : Relation.ReflTransGen (Child U) w (e a) := by
  have : e a ∈ descendants U w := h.image ▸ Finset.mem_image_of_mem e (mem_descendants.2 ha)
  exact mem_descendants.1 this

private theorem PendantEmb.surj (h : PendantEmb T v U w e) {y : Fin m}
    (hy : Relation.ReflTransGen (Child U) w y) :
    ∃ a, Relation.ReflTransGen (Child T) v a ∧ e a = y := by
  have : y ∈ (descendants T v).image e := h.image ▸ mem_descendants.2 hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 this
  exact ⟨a, mem_descendants.1 ha, rfl⟩

private theorem PendantEmb.dist (h : PendantEmb T v U w e) {a : Fin n}
    (ha : Relation.ReflTransGen (Child T) v a) :
    U.graph.dist U.root (e a) + T.graph.dist T.root v =
      T.graph.dist T.root a + U.graph.dist U.root w := by
  induction hd : T.graph.dist T.root a using Nat.strong_induction_on generalizing a with
  | _ k ih =>
    by_cases hav : a = v
    · subst hav
      rw [h.root]
      omega
    · obtain ⟨p, hp⟩ : ∃ p, Child T p a := by
        rcases ha.cases_tail with h' | ⟨p, -, hp⟩
        · exact absurd h' hav
        · exact ⟨p, hp⟩
      have hpv := parent_rtg ha hav hp
      have ihp := ih _ (by rw [← hd, hp.2]; omega) hpv rfl
      have hadj : U.graph.Adj (e p) (e a) :=
        (h.adj p (mem_descendants.2 hpv) a (mem_descendants.2 ha)).2 hp.1
      rcases adj_child_or hadj with hc | hc
      · have := hc.2; have := hp.2; omega
      · exfalso
        by_cases hpv' : p = v
        · subst hpv'
          rw [h.root] at hc
          have := dist_le_of_rtg (h.mem ha)
          have := hc.2
          omega
        · obtain ⟨q, hq⟩ : ∃ q, Child T q p := by
            rcases hpv.cases_tail with h' | ⟨q, -, hq⟩
            · exact absurd h' hpv'
            · exact ⟨q, hq⟩
          have hqv := parent_rtg hpv hpv' hq
          have ihq := ih _ (by rw [← hd, hp.2, hq.2]; omega) hqv rfl
          have hadj' : U.graph.Adj (e q) (e p) :=
            (h.adj q (mem_descendants.2 hqv) p (mem_descendants.2 hpv)).2 hq.1
          have hcq : Child U (e q) (e p) := by
            refine ⟨hadj', ?_⟩
            have := hq.2
            omega
          have := e.injective (child_unique hcq hc)
          subst this
          have := hp.2; have := hq.2; omega

private theorem PendantEmb.child_iff (h : PendantEmb T v U w e) {a b : Fin n}
    (ha : Relation.ReflTransGen (Child T) v a) (hb : Relation.ReflTransGen (Child T) v b) :
    Child U (e a) (e b) ↔ Child T a b := by
  have h1 := h.dist ha
  have h2 := h.dist hb
  unfold Child
  rw [h.adj a (mem_descendants.2 ha) b (mem_descendants.2 hb)]
  constructor
  · rintro ⟨hab, hd⟩; exact ⟨hab, by omega⟩
  · rintro ⟨hab, hd⟩; exact ⟨hab, by omega⟩

private theorem PendantEmb.leaf_iff (h : PendantEmb T v U w e) {a : Fin n}
    (ha : Relation.ReflTransGen (Child T) v a) : children U (e a) = ∅ ↔ children T a = ∅ := by
  constructor
  · intro hU
    refine Finset.eq_empty_of_forall_notMem fun b hb => ?_
    have hb' := mem_children.1 hb
    have : e b ∈ children U (e a) :=
      mem_children.2 ((h.child_iff ha (ha.tail hb')).2 hb')
    rw [hU] at this
    exact Finset.notMem_empty _ this
  · intro hT
    refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
    have hy' := mem_children.1 hy
    obtain ⟨b, hb, rfl⟩ := h.surj ((h.mem ha).tail hy')
    have : b ∈ children T a := mem_children.2 ((h.child_iff ha hb).1 hy')
    rw [hT] at this
    exact Finset.notMem_empty _ this

private theorem PendantEmb.rtg (h : PendantEmb T v U w e) {a b : Fin n}
    (ha : Relation.ReflTransGen (Child T) v a) (hab : Relation.ReflTransGen (Child T) a b) :
    Relation.ReflTransGen (Child U) (e a) (e b) := by
  induction hab with
  | refl => exact .refl
  | @tail b c hb hbc ih =>
    exact ih.tail ((h.child_iff (ha.trans hb) ((ha.trans hb).tail hbc)).2 hbc)

private theorem PendantEmb.connected (h : PendantEmb T v U w e) {S : Finset (Fin n)}
    (hS : ∀ a ∈ S, Relation.ReflTransGen (Child T) v a) (hc : ConnectedVertices T S) :
    ConnectedVertices U (S.image e) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.image_empty]
    exact connected_empty
  obtain ⟨t, ht⟩ := rooted_of_connected hc hne
  refine connected_of_rooted ⟨Finset.mem_image_of_mem e ht.1, fun x hx => ?_, fun x hx hxt => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact h.rtg (hS t ht.1) (ht.2.1 a ha)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨p, hp, hpa⟩ := ht.2.2 a ha fun h' => hxt (h' ▸ rfl)
    exact ⟨e p, Finset.mem_image_of_mem e hp, (h.child_iff (hS p hp) (hS a ha)).2 hpa⟩

private theorem mem_subtreeLeaves_root {k : ℕ} {U : RootedTree k} {y : Fin k} :
    y ∈ subtreeLeaves U U.root ↔ children U y = ∅ := by
  rw [mem_subtreeLeaves]
  exact ⟨fun h => h.2, fun h => ⟨rtg_root y, h⟩⟩

/-- A semiminimal extension is root-minimal. -/
private theorem IsSemiminimal.rootMin {C : Coloring n} (hC : IsSemiminimal T v C) :
    RootMin T v C := by
  obtain ⟨hext, m, U, w, e, D, -, -, he1, he2, he3, hD, hres⟩ := hC
  have h : PendantEmb T v U w e := ⟨he1, he2, he3⟩
  refine ⟨hext, fun B hB S hS hL hvS hconn => ?_⟩
  have hBi : B.image e ∈ restrictColoring D (descendants U w) :=
    hres ▸ Finset.mem_image_of_mem _ hB
  obtain ⟨B', hB', hB'eq, hne⟩ := mem_restrictColoring.1 hBi
  have hBv : ∀ a ∈ B, Relation.ReflTransGen (Child T) v a := fun a ha => hext.subset hB ha
  have hSv : ∀ a ∈ S, Relation.ReflTransGen (Child T) v a := fun a ha => hBv a (hS ha)
  have hmemB' : ∀ a ∈ B, e a ∈ B' := fun a ha =>
    (Finset.mem_inter.1 (hB'eq ▸ Finset.mem_image_of_mem e ha : e a ∈ B' ∩ _)).1
  have hleafS : ∀ a ∈ B, children U (e a) = ∅ → a ∈ S := fun a ha hl =>
    hL (Finset.mem_inter.2 ⟨ha, mem_subtreeLeaves.2 ⟨hBv a ha, (h.leaf_iff (hBv a ha)).1 hl⟩⟩)
  suffices hsuff : B.image e ⊆ S.image e by
    intro a ha
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 (hsuff (Finset.mem_image_of_mem e ha))
    exact e.injective hba ▸ hb
  by_cases hsub : ∀ y ∈ B', y ∈ descendants U w
  · have hBeq : B' = B.image e := by
      rw [← hB'eq]
      exact (Finset.inter_eq_left.2 hsub).symm
    rw [← hBeq]
    refine hD.2 B' hB' (S.image e) (hBeq ▸ Finset.image_subset_image hS) (fun y hy => ?_)
      (h.connected hSv hconn)
    obtain ⟨hyB, hyL⟩ := Finset.mem_inter.1 hy
    rw [hBeq] at hyB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hyB
    exact Finset.mem_image_of_mem e (hleafS a ha (mem_subtreeLeaves.1 hyL).2)
  · push Not at hsub
    obtain ⟨y, hyB', hyw⟩ := hsub
    obtain ⟨t', ht'⟩ := rooted_of_connected (hD.1.1 B' hB').2.2 ⟨y, hyB'⟩
    have ht'w : t' ∉ descendants U w := fun h' =>
      hyw (mem_descendants.2 ((mem_descendants.1 h').trans (ht'.2.1 y hyB')))
    obtain ⟨b0, hb0⟩ := hne
    rw [← hB'eq] at hb0
    obtain ⟨hb0B', hb0w⟩ := Finset.mem_inter.1 hb0
    have hwB' : w ∈ B' := by
      have hcmp : U.graph.dist U.root t' ≤ U.graph.dist U.root w := by
        by_contra hlt
        exact ht'w (mem_descendants.2 (rtg_of_rtg_rtg (mem_descendants.1 hb0w)
          (ht'.2.1 b0 hb0B') (by omega)))
      exact ht'.anc hb0B' (rtg_of_rtg_rtg (ht'.2.1 b0 hb0B') (mem_descendants.1 hb0w) hcmp)
        (mem_descendants.1 hb0w)
    have hvB : v ∈ B := by
      have : w ∈ B.image e := by
        rw [← hB'eq]
        exact Finset.mem_inter.2 ⟨hwB', mem_descendants.2 .refl⟩
      obtain ⟨a, ha, hae⟩ := Finset.mem_image.1 this
      rw [← h.root] at hae
      exact e.injective hae ▸ ha
    have hvS := hvS hvB
    have hSr : Rooted T S v := rooted_of_connected_of_mem hconn hvS hSv
    have hsub' := hD.2 B' hB' ((B'.filter fun y => y ∉ descendants U w) ∪ S.image e)
      (Finset.union_subset (Finset.filter_subset _ _) fun y hy => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
        exact hmemB' a (hS ha))
      (fun y hy => by
        obtain ⟨hyB, hyL⟩ := Finset.mem_inter.1 hy
        by_cases hyw : y ∈ descendants U w
        · have : y ∈ B.image e := by
            rw [← hB'eq]
            exact Finset.mem_inter.2 ⟨hyB, hyw⟩
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 this
          exact Finset.mem_union_right _
            (Finset.mem_image_of_mem e (hleafS a ha (mem_subtreeLeaves.1 hyL).2))
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hyB, hyw⟩))
      (connected_of_rooted ⟨Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ht'.1, ht'w⟩),
        fun x hx => by
          rcases Finset.mem_union.1 hx with hx | hx
          · exact ht'.2.1 x (Finset.mem_filter.1 hx).1
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
            exact ht'.2.1 _ (hmemB' a (hS ha)),
        fun x hx hxt => by
          rcases Finset.mem_union.1 hx with hx | hx
          · obtain ⟨hxB, hxw⟩ := Finset.mem_filter.1 hx
            obtain ⟨p, hp, hpx⟩ := ht'.2.2 x hxB hxt
            exact ⟨p, Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, fun hpw =>
              hxw (mem_descendants.2 ((mem_descendants.1 hpw).tail hpx))⟩), hpx⟩
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
            by_cases hav : a = v
            · subst hav
              rw [h.root] at hxt ⊢
              obtain ⟨p, hp, hpx⟩ := ht'.2.2 w hwB' hxt
              refine ⟨p, Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, fun hpw => ?_⟩), hpx⟩
              have := dist_le_of_rtg (mem_descendants.1 hpw)
              have := hpx.2
              omega
            · obtain ⟨q, hq, hqa⟩ := hSr.2.2 a ha hav
              exact ⟨e q, Finset.mem_union_right _ (Finset.mem_image_of_mem e hq),
                (h.child_iff (hSv q hq) (hSv a ha)).2 hqa⟩⟩)
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
    rcases Finset.mem_union.1 (hsub' (hmemB' a ha)) with h' | h'
    · exact absurd (mem_descendants.2 (h.mem (hBv a ha))) (Finset.mem_filter.1 h').2
    · exact h'

end Transport

/-! ### Trees given by a parent function -/

section ParentGraph

variable {V : Type*}

/-- The graph joining every vertex other than `r` to its parent `par x`. -/
private def parentGraph (r : V) (par : V → V) : SimpleGraph V :=
  SimpleGraph.fromRel fun a b => a ≠ r ∧ par a = b

variable {r : V} {par : V → V} {h : V → ℕ}

private theorem parentGraph_adj {a b : V} : (parentGraph r par).Adj a b ↔
    a ≠ b ∧ ((a ≠ r ∧ par a = b) ∨ (b ≠ r ∧ par b = a)) := by
  unfold parentGraph
  exact SimpleGraph.fromRel_adj _ a b

private theorem pg_adj_h (hpar : ∀ x, x ≠ r → h (par x) + 1 = h x) {a b : V}
    (hab : (parentGraph r par).Adj a b) : h a = h b + 1 ∨ h b = h a + 1 := by
  rcases (parentGraph_adj.1 hab).2 with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
  · exact Or.inl (hpar a ha).symm
  · exact Or.inr (hpar b hb).symm

private theorem pg_par_adj (hpar : ∀ x, x ≠ r → h (par x) + 1 = h x) {x : V} (hx : x ≠ r) :
    (parentGraph r par).Adj x (par x) := by
  refine parentGraph_adj.2 ⟨fun h' => ?_, Or.inl ⟨hx, rfl⟩⟩
  have := hpar x hx
  rw [← h'] at this
  omega

private theorem pg_reach (hpar : ∀ x, x ≠ r → h (par x) + 1 = h x) (x : V) :
    (parentGraph r par).Reachable r x := by
  induction hx : h x using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    by_cases hxr : x = r
    · subst hxr; rfl
    · exact (ih _ (by rw [← hx, ← hpar x hxr]; omega) (par x) rfl).trans
        (pg_par_adj hpar hxr).symm.reachable

private theorem pg_walk (hpar : ∀ x, x ≠ r → h (par x) + 1 = h x) {a b : V}
    (p : (parentGraph r par).Walk a b) : h b ≤ h a + p.length := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    rw [SimpleGraph.Walk.length_cons]
    rcases pg_adj_h hpar hadj with h1 | h1 <;> omega

private theorem pg_connected (hpar : ∀ x, x ≠ r → h (par x) + 1 = h x) :
    (parentGraph r par).Connected :=
  (SimpleGraph.connected_iff _).2 ⟨fun a b => (pg_reach hpar a).symm.trans (pg_reach hpar b), ⟨r⟩⟩

private theorem pg_dist (hr : h r = 0) (hpar : ∀ x, x ≠ r → h (par x) + 1 = h x) (x : V) :
    (parentGraph r par).dist r x = h x := by
  apply le_antisymm
  · induction hx : h x using Nat.strong_induction_on generalizing x with
    | _ k ih =>
      by_cases hxr : x = r
      · subst hxr; simp
      · have h1 := ih _ (by rw [← hx, ← hpar x hxr]; omega) (par x) rfl
        have h2 := (pg_connected hpar).dist_triangle (u := r) (v := par x) (w := x)
        rw [SimpleGraph.dist_eq_one_iff_adj.2 (pg_par_adj hpar hxr).symm] at h2
        have := hpar x hxr
        omega
  · obtain ⟨p, hp⟩ := (pg_reach hpar x).exists_walk_length_eq_dist
    have := pg_walk hpar p
    rw [hr] at this
    omega

private theorem natCard_ne [Finite V] (x : V) : Nat.card {y : V // y ≠ x} + 1 = Nat.card V := by
  have := Fintype.ofFinite V
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_ne',
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Nat.card_eq_fintype_card]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  omega

private theorem pg_isTree [Finite V] (hpar : ∀ x, x ≠ r → h (par x) + 1 = h x) :
    (parentGraph r par).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨pg_connected hpar, ?_⟩
  have hedge : (parentGraph r par).edgeSet =
      Set.range fun x : {x : V // x ≠ r} => s(x.1, par x.1) := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet, parentGraph_adj, Set.mem_range]
      constructor
      · rintro ⟨-, ⟨ha, rfl⟩ | ⟨hb, rfl⟩⟩
        · exact ⟨⟨a, ha⟩, rfl⟩
        · exact ⟨⟨b, hb⟩, Sym2.eq_swap⟩
      · rintro ⟨⟨x, hx⟩, hxe⟩
        rcases Sym2.eq_iff.1 hxe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(pg_par_adj hpar hx).ne, Or.inl ⟨hx, rfl⟩⟩
        · exact ⟨(pg_par_adj hpar hx).ne.symm, Or.inr ⟨hx, rfl⟩⟩
  have hinj : Function.Injective fun x : {x : V // x ≠ r} => s(x.1, par x.1) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hxy' : s(x, par x) = s(y, par y) := hxy
    rcases Sym2.eq_iff.1 hxy' with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h1
    · exfalso
      have e1 := hpar x hx
      have e2 := hpar y hy
      rw [h2] at e1
      rw [← h1] at e2
      omega
  rw [hedge, Nat.card_range_of_injective hinj]
  exact natCard_ne r

end ParentGraph

/-! ### A larger phylogenetic tree containing a pendant copy of a subtree -/

section Extend

variable {n : ℕ} {T : RootedTree n} {v : Fin n}

private def eEmb (n : ℕ) : Fin n ↪ Fin (n + 2) :=
  ⟨fun a => ⟨a.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

private def rN (n : ℕ) : Fin (n + 2) := ⟨n + 1, by omega⟩

private def xN (n : ℕ) : Fin (n + 2) := ⟨n, by omega⟩

open Classical in
/-- The parent of a vertex of `T` (the vertex itself at the root). -/
private noncomputable def parT (T : RootedTree n) (a : Fin n) : Fin n :=
  if h : ∃ p, Child T p a then h.choose else a

open Classical in
/-- Parents in the larger tree: the subtree at `v` keeps its parents, `v`, every other vertex of
`T` and a new leaf hang from a new root. -/
private noncomputable def extPar (T : RootedTree n) (v : Fin n) (y : Fin (n + 2)) : Fin (n + 2) :=
  if hy : y.1 < n then
    (if Relation.ReflTransGen (Child T) v ⟨y.1, hy⟩ ∧ (⟨y.1, hy⟩ : Fin n) ≠ v then
      eEmb n (parT T ⟨y.1, hy⟩) else rN n)
  else rN n

open Classical in
/-- Depths in the larger tree. -/
private noncomputable def extH (T : RootedTree n) (v : Fin n) (y : Fin (n + 2)) : ℕ :=
  if hy : y.1 < n then
    (if Relation.ReflTransGen (Child T) v ⟨y.1, hy⟩ then
      T.graph.dist T.root ⟨y.1, hy⟩ - T.graph.dist T.root v + 1 else 1)
  else if y.1 = n then 1 else 0

private theorem parT_spec {a p : Fin n} (h : Child T p a) : parT T a = p := by
  have hex : ∃ p, Child T p a := ⟨p, h⟩
  rw [parT, dite_eq_left hex]
  exact child_unique hex.choose_spec h

private theorem eEmb_val (a : Fin n) : (eEmb n a).1 = a.1 := rfl

private theorem fin_cases (y : Fin (n + 2)) : (∃ a, y = eEmb n a) ∨ y = xN n ∨ y = rN n := by
  by_cases hy : y.1 < n
  · exact Or.inl ⟨⟨y.1, hy⟩, Fin.ext rfl⟩
  · by_cases hy' : y.1 = n
    · exact Or.inr (Or.inl (Fin.ext hy'))
    · exact Or.inr (Or.inr (Fin.ext (by simp only [rN]; omega)))

private theorem eEmb_ne_x (a : Fin n) : eEmb n a ≠ xN n := fun h => by
  have := congrArg Fin.val h
  simp only [eEmb_val, xN] at this
  omega

private theorem eEmb_ne_r (a : Fin n) : eEmb n a ≠ rN n := fun h => by
  have := congrArg Fin.val h
  simp only [eEmb_val, rN] at this
  omega

private theorem x_ne_r : xN n ≠ rN n := fun h => by
  have := congrArg Fin.val h
  simp only [xN, rN] at this
  omega

open Classical in
private theorem extPar_e (a : Fin n) : extPar T v (eEmb n a) =
    if Relation.ReflTransGen (Child T) v a ∧ a ≠ v then eEmb n (parT T a) else rN n := by
  unfold extPar
  rw [dite_eq_left (show ((eEmb n) a).1 < n from a.2)]
  rfl

private theorem extPar_x : extPar T v (xN n) = rN n := by
  unfold extPar
  rw [dite_eq_right (by simp [xN])]

open Classical in
private theorem extH_e (a : Fin n) : extH T v (eEmb n a) =
    if Relation.ReflTransGen (Child T) v a then
      T.graph.dist T.root a - T.graph.dist T.root v + 1 else 1 := by
  unfold extH
  rw [dite_eq_left (show ((eEmb n) a).1 < n from a.2)]
  rfl

private theorem extH_x : extH T v (xN n) = 1 := by
  unfold extH
  rw [dite_eq_right (by simp [xN]), ite_eq_left (by simp [xN])]

private theorem extH_r : extH T v (rN n) = 0 := by
  unfold extH
  rw [dite_eq_right (by simp [rN]), ite_eq_right (by simp [rN])]

private theorem exists_parent_of_rtg {a : Fin n} (ha : Relation.ReflTransGen (Child T) v a)
    (hav : a ≠ v) : ∃ p, Child T p a := by
  rcases ha.cases_tail with h | ⟨p, -, hp⟩
  · exact absurd h hav
  · exact ⟨p, hp⟩

private theorem extH_spec : ∀ y, y ≠ rN n → extH T v (extPar T v y) + 1 = extH T v y := by
  intro y hy
  rcases fin_cases y with ⟨a, rfl⟩ | rfl | rfl
  · rw [extPar_e]
    split_ifs with h1
    · obtain ⟨p, hp⟩ := exists_parent_of_rtg h1.1 h1.2
      rw [parT_spec hp, extH_e, extH_e, ite_eq_left (parent_rtg h1.1 h1.2 hp),
        ite_eq_left h1.1]
      have := hp.2
      have := dist_le_of_rtg (parent_rtg h1.1 h1.2 hp)
      omega
    · rw [extH_r, extH_e]
      split_ifs with h2
      · have : a = v := by
          by_contra hav
          exact h1 ⟨h2, hav⟩
        subst this
        omega
      · rfl
  · rw [extPar_x, extH_r, extH_x]
  · exact absurd rfl hy

/-- The larger tree: a new root with children `v`, a new leaf, and the remaining vertices. -/
private noncomputable def extTree (T : RootedTree n) (v : Fin n) : RootedTree (n + 2) :=
  ⟨parentGraph (rN n) (extPar T v), rN n, pg_isTree extH_spec⟩

private theorem extTree_child {a b : Fin (n + 2)} :
    Child (extTree T v) a b ↔ b ≠ rN n ∧ extPar T v b = a := by
  change (parentGraph (rN n) (extPar T v)).Adj a b ∧
      (parentGraph (rN n) (extPar T v)).dist (rN n) b =
        (parentGraph (rN n) (extPar T v)).dist (rN n) a + 1 ↔ _
  rw [pg_dist extH_r extH_spec, pg_dist extH_r extH_spec, parentGraph_adj]
  constructor
  · rintro ⟨⟨-, ⟨ha, rfl⟩ | hb⟩, hd⟩
    · have := extH_spec (T := T) (v := v) a ha
      omega
    · exact hb
  · rintro ⟨hb, rfl⟩
    have := extH_spec (T := T) (v := v) b hb
    refine ⟨⟨fun h' => ?_, Or.inr ⟨hb, rfl⟩⟩, by omega⟩
    rw [h'] at this
    omega

private theorem extTree_root : (extTree T v).root = rN n := rfl

private theorem ext_child_e_iff {a : Fin n} (ha : Relation.ReflTransGen (Child T) v a)
    {z : Fin (n + 2)} : Child (extTree T v) (eEmb n a) z ↔ ∃ b, z = eEmb n b ∧ Child T a b := by
  rw [extTree_child]
  constructor
  · rintro ⟨hz, hpar⟩
    rcases fin_cases z with ⟨b, rfl⟩ | rfl | rfl
    · rw [extPar_e] at hpar
      split_ifs at hpar with h1
      · obtain ⟨p, hp⟩ := exists_parent_of_rtg h1.1 h1.2
        rw [parT_spec hp] at hpar
        exact ⟨b, rfl, (eEmb n).injective hpar ▸ hp⟩
      · exact absurd hpar.symm (eEmb_ne_r a)
    · rw [extPar_x] at hpar
      exact absurd hpar.symm (eEmb_ne_r a)
    · exact absurd rfl hz
  · rintro ⟨b, rfl, hab⟩
    have hb := ha.tail hab
    have hbv : b ≠ v := by
      rintro rfl
      exact not_rtg_of_child hab ha
    refine ⟨eEmb_ne_r b, ?_⟩
    rw [extPar_e, ite_eq_left (show Relation.ReflTransGen (Child T) v b ∧ b ≠ v from ⟨hb, hbv⟩),
      parT_spec hab]

private theorem ext_no_child_e {c : Fin n} (hc : ¬ Relation.ReflTransGen (Child T) v c)
    {z : Fin (n + 2)} : ¬ Child (extTree T v) (eEmb n c) z := by
  rw [extTree_child]
  rintro ⟨hz, hpar⟩
  rcases fin_cases z with ⟨b, rfl⟩ | rfl | rfl
  · rw [extPar_e] at hpar
    split_ifs at hpar with h1
    · obtain ⟨p, hp⟩ := exists_parent_of_rtg h1.1 h1.2
      rw [parT_spec hp] at hpar
      exact hc ((eEmb n).injective hpar ▸ parent_rtg h1.1 h1.2 hp)
    · exact eEmb_ne_r c hpar.symm
  · rw [extPar_x] at hpar
    exact eEmb_ne_r c hpar.symm
  · exact hz rfl

private theorem ext_no_child_x {z : Fin (n + 2)} : ¬ Child (extTree T v) (xN n) z := by
  rw [extTree_child]
  rintro ⟨hz, hpar⟩
  rcases fin_cases z with ⟨b, rfl⟩ | rfl | rfl
  · rw [extPar_e] at hpar
    split_ifs at hpar
    · exact eEmb_ne_x _ hpar
    · exact x_ne_r hpar.symm
  · rw [extPar_x] at hpar
    exact x_ne_r hpar.symm
  · exact hz rfl

private theorem ext_child_r_e : Child (extTree T v) (rN n) (eEmb n v) := by
  rw [extTree_child, extPar_e, ite_eq_right (fun h => h.2 rfl)]
  exact ⟨eEmb_ne_r v, rfl⟩

private theorem ext_child_r_x : Child (extTree T v) (rN n) (xN n) := by
  rw [extTree_child, extPar_x]
  exact ⟨x_ne_r, rfl⟩

private theorem ext_child_r_e_eq {a : Fin n} (ha : Relation.ReflTransGen (Child T) v a)
    (h : Child (extTree T v) (rN n) (eEmb n a)) : a = v := by
  rw [extTree_child, extPar_e] at h
  split_ifs at h with h1
  · exact absurd h.2 (eEmb_ne_r _)
  · by_contra hav
    exact h1 ⟨ha, hav⟩

private theorem ext_rtg_e_iff {a : Fin n} (ha : Relation.ReflTransGen (Child T) v a)
    {y : Fin (n + 2)} : Relation.ReflTransGen (Child (extTree T v)) (eEmb n a) y ↔
      ∃ b, Relation.ReflTransGen (Child T) a b ∧ y = eEmb n b := by
  constructor
  · intro hy
    induction hy with
    | refl => exact ⟨a, .refl, rfl⟩
    | @tail y z _ hyz ih =>
      obtain ⟨b, hab, rfl⟩ := ih
      obtain ⟨c, rfl, hbc⟩ := (ext_child_e_iff (ha.trans hab)).1 hyz
      exact ⟨c, hab.tail hbc, rfl⟩
  · rintro ⟨b, hab, rfl⟩
    induction hab with
    | refl => exact .refl
    | @tail b c hb hbc ih => exact ih.tail ((ext_child_e_iff (ha.trans hb)).2 ⟨c, rfl, hbc⟩)

private theorem ext_pendant : PendantEmb T v (extTree T v) (eEmb n v) (eEmb n) where
  root := rfl
  image := by
    ext y
    rw [Finset.mem_image, mem_descendants, ext_rtg_e_iff .refl]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, mem_descendants.1 ha, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, mem_descendants.2 hb, rfl⟩
  adj := by
    intro a ha b hb
    have ha := mem_descendants.1 ha
    have hb := mem_descendants.1 hb
    constructor
    · intro h
      rcases adj_child_or h with h1 | h1
      · obtain ⟨c, hc, hac⟩ := (ext_child_e_iff ha).1 h1
        rw [(eEmb n).injective hc]
        exact hac.1
      · obtain ⟨c, hc, hbc⟩ := (ext_child_e_iff hb).1 h1
        rw [(eEmb n).injective hc]
        exact hbc.1.symm
    · intro h
      rcases adj_child_or h with h1 | h1
      · exact ((ext_child_e_iff ha).2 ⟨b, rfl, h1⟩).1
      · exact ((ext_child_e_iff hb).2 ⟨a, rfl, h1⟩).1.symm

private theorem ext_leaf_x : children (extTree T v) (xN n) = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hz => ext_no_child_x (mem_children.1 hz)

private theorem ext_leaf_c {c : Fin n} (hc : ¬ Relation.ReflTransGen (Child T) v c) :
    children (extTree T v) (eEmb n c) = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hz => ext_no_child_e hc (mem_children.1 hz)

private theorem ext_not_leaf_r : children (extTree T v) (rN n) ≠ ∅ := fun h => by
  have : xN n ∈ children (extTree T v) (rN n) := mem_children.2 ext_child_r_x
  rw [h] at this
  exact Finset.notMem_empty _ this

private theorem ext_isPhylogenetic (hT : IsPhylogenetic T) : IsPhylogenetic (extTree T v) := by
  intro y
  rcases fin_cases y with ⟨a, rfl⟩ | rfl | rfl
  · by_cases ha : Relation.ReflTransGen (Child T) v a
    · have : children (extTree T v) (eEmb n a) = (children T a).map (eEmb n) := by
        ext z
        rw [mem_children, ext_child_e_iff ha, Finset.mem_map]
        constructor
        · rintro ⟨b, rfl, hab⟩
          exact ⟨b, mem_children.2 hab, rfl⟩
        · rintro ⟨b, hb, rfl⟩
          exact ⟨b, rfl, mem_children.1 hb⟩
      rw [this, Finset.card_map]
      exact hT a
    · rw [ext_leaf_c ha]
      exact Or.inl rfl
  · rw [ext_leaf_x]
    exact Or.inl rfl
  · refine Or.inr ?_
    have h1 : eEmb n v ∈ children (extTree T v) (rN n) := mem_children.2 ext_child_r_e
    have h2 : xN n ∈ children (extTree T v) (rN n) := mem_children.2 ext_child_r_x
    exact Finset.one_lt_card.2 ⟨_, h1, _, h2, eEmb_ne_x v⟩

end Extend

/-! ### Root-minimal extensions are semiminimal -/

section Semiminimal

variable {n : ℕ} {T : RootedTree n} {v : Fin n}

/-- The class of the larger tree extending a class of `C`: the class of `v` also gets the new
root and the new leaf. -/
private def extClass (v : Fin n) (B : Finset (Fin n)) : Finset (Fin (n + 2)) :=
  if v ∈ B then insert (rN n) (insert (xN n) (B.image (eEmb n))) else B.image (eEmb n)

open Classical in
/-- A minimal extension of the larger tree restricting to `C`. -/
private noncomputable def extColoring (T : RootedTree n) (v : Fin n) (C : Coloring n) :
    Coloring (n + 2) :=
  C.image (extClass v) ∪
    ((Finset.univ.filter fun c => ¬ Relation.ReflTransGen (Child T) v c).image
      fun c => {eEmb n c}) ∪
    (if ∃ B ∈ C, v ∈ B then ∅ else {{xN n}})

private theorem mem_extClass {B : Finset (Fin n)} {y : Fin (n + 2)} :
    y ∈ extClass v B ↔ (v ∈ B ∧ (y = rN n ∨ y = xN n)) ∨ ∃ a ∈ B, eEmb n a = y := by
  unfold extClass
  split_ifs with h
  · simp only [Finset.mem_insert, Finset.mem_image, h, true_and]
    tauto
  · simp [h]

private theorem mem_extColoring {C : Coloring n} {X : Finset (Fin (n + 2))} :
    X ∈ extColoring T v C ↔ (∃ B ∈ C, extClass v B = X) ∨
      (∃ c, ¬ Relation.ReflTransGen (Child T) v c ∧ {eEmb n c} = X) ∨
      ((¬ ∃ B ∈ C, v ∈ B) ∧ X = {xN n}) := by
  unfold extColoring
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with hc
  · simp [hc]
  · simp [hc, or_assoc]

private theorem extClass_inter {B : Finset (Fin n)}
    (hB : ∀ a ∈ B, Relation.ReflTransGen (Child T) v a) :
    extClass v B ∩ (descendants T v).image (eEmb n) = B.image (eEmb n) := by
  ext y
  rw [Finset.mem_inter, mem_extClass, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨h | h, ⟨a, -, rfl⟩⟩
    · rcases h.2 with h' | h'
      · exact absurd h' (eEmb_ne_r a)
      · exact absurd h' (eEmb_ne_x a)
    · exact h
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Or.inr ⟨a, ha, rfl⟩, ⟨a, mem_descendants.2 (hB a ha), rfl⟩⟩

/-- Which classes of the extended coloring contain a given vertex. -/
private theorem extColoring_owner {C : Coloring n}
    {X : Finset (Fin (n + 2))} (hX : X ∈ extColoring T v C) {y : Fin (n + 2)} (hy : y ∈ X) :
    (∃ B ∈ C, X = extClass v B ∧ (y = rN n ∨ y = xN n → v ∈ B) ∧
        ∀ a, y = eEmb n a → a ∈ B) ∨
      (∃ c, ¬ Relation.ReflTransGen (Child T) v c ∧ X = {eEmb n c} ∧ y = eEmb n c) ∨
      ((¬ ∃ B ∈ C, v ∈ B) ∧ X = {xN n} ∧ y = xN n) := by
  rcases mem_extColoring.1 hX with ⟨B, hB, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨hno, rfl⟩
  · refine Or.inl ⟨B, hB, rfl, fun h => ?_, fun a ha => ?_⟩
    · rcases mem_extClass.1 hy with h' | ⟨a, -, rfl⟩
      · exact h'.1
      · rcases h with h | h
        · exact absurd h (eEmb_ne_r a)
        · exact absurd h (eEmb_ne_x a)
    · subst ha
      rcases mem_extClass.1 hy with h' | ⟨b, hb, hba⟩
      · rcases h'.2 with h | h
        · exact absurd h (eEmb_ne_r a)
        · exact absurd h (eEmb_ne_x a)
      · exact (eEmb n).injective hba ▸ hb
  · exact Or.inr (Or.inl ⟨c, hc, rfl, Finset.mem_singleton.1 hy⟩)
  · exact Or.inr (Or.inr ⟨hno, rfl, Finset.mem_singleton.1 hy⟩)

private theorem extColoring_eq_of_mem {C : Coloring n} (hC : IsExtension T v C)
    {X₁ X₂ : Finset (Fin (n + 2))} (hX₁ : X₁ ∈ extColoring T v C)
    (hX₂ : X₂ ∈ extColoring T v C) {y : Fin (n + 2)} (hy₁ : y ∈ X₁) (hy₂ : y ∈ X₂) : X₁ = X₂ := by
  have key : ∀ B ∈ C, ∀ c, ¬ Relation.ReflTransGen (Child T) v c → y = eEmb n c →
      (∀ a, y = eEmb n a → a ∈ B) → False := fun B hB c hc hyc h =>
    hc (hC.subset hB (h c hyc))
  rcases extColoring_owner hX₁ hy₁ with ⟨B₁, hB₁, rfl, h₁r, h₁e⟩ | ⟨c₁, hc₁, rfl, e₁⟩ |
      ⟨hno₁, rfl, e₁⟩ <;>
    rcases extColoring_owner hX₂ hy₂ with ⟨B₂, hB₂, rfl, h₂r, h₂e⟩ | ⟨c₂, hc₂, rfl, e₂⟩ |
      ⟨hno₂, rfl, e₂⟩
  · rcases fin_cases y with ⟨a, rfl⟩ | rfl | rfl
    · rw [hC.eq_of_mem hB₁ hB₂ (h₁e a rfl) (h₂e a rfl)]
    · rw [hC.eq_of_mem hB₁ hB₂ (h₁r (Or.inr rfl)) (h₂r (Or.inr rfl))]
    · rw [hC.eq_of_mem hB₁ hB₂ (h₁r (Or.inl rfl)) (h₂r (Or.inl rfl))]
  · exact (key B₁ hB₁ c₂ hc₂ e₂ h₁e).elim
  · exact (hno₂ ⟨B₁, hB₁, h₁r (Or.inr e₂)⟩).elim
  · exact (key B₂ hB₂ c₁ hc₁ e₁ h₂e).elim
  · rw [← e₁, ← e₂]
  · exact absurd (e₁.symm.trans e₂) (eEmb_ne_x c₁)
  · exact (hno₁ ⟨B₂, hB₂, h₂r (Or.inr e₁)⟩).elim
  · exact absurd (e₂.symm.trans e₁) (eEmb_ne_x c₂)
  · rfl

private theorem ext_rooted_back {S0 : Finset (Fin n)}
    (hS0 : ∀ a ∈ S0, Relation.ReflTransGen (Child T) v a)
    (hc : ConnectedVertices (extTree T v) (S0.image (eEmb n))) : ConnectedVertices T S0 := by
  have hP := (ext_pendant : PendantEmb T v (extTree T v) (eEmb n v) (eEmb n))
  rcases S0.eq_empty_or_nonempty with rfl | hne
  · exact connected_empty
  obtain ⟨t, ht⟩ := rooted_of_connected hc (hne.image _)
  obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.1 ht.1
  refine connected_of_rooted ⟨ht0, fun a ha => ?_, fun a ha hat => ?_⟩
  · obtain ⟨b, hb, hab⟩ := (ext_rtg_e_iff (hS0 t0 ht0)).1 (ht.2.1 _ (Finset.mem_image_of_mem _ ha))
    exact (eEmb n).injective hab ▸ hb
  · obtain ⟨p, hp, hpa⟩ := ht.2.2 _ (Finset.mem_image_of_mem _ ha)
      fun h => hat ((eEmb n).injective h)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨q, hq, (hP.child_iff (hS0 q hq) (hS0 a ha)).1 hpa⟩

private theorem ext_isMinimal {C : Coloring n} (hC : RootMin T v C) :
    IsMinimal (extTree T v) (extTree T v).root (extColoring T v C) := by
  have hP := (ext_pendant : PendantEmb T v (extTree T v) (eEmb n v) (eEmb n))
  have hE := hC.1
  have hleafe : ∀ a, Relation.ReflTransGen (Child T) v a → children T a = ∅ →
      eEmb n a ∈ subtreeLeaves (extTree T v) (extTree T v).root := fun a ha hl =>
    mem_subtreeLeaves_root.2 ((hP.leaf_iff ha).2 hl)
  have hsingle : ∀ y : Fin (n + 2), ConnectedVertices (extTree T v) {y} := fun y =>
    connected_of_rooted ⟨Finset.mem_singleton_self y,
      fun z hz => Finset.mem_singleton.1 hz ▸ .refl,
      fun z hz hne => absurd (Finset.mem_singleton.1 hz) hne⟩
  refine ⟨⟨fun X hX => ⟨fun y _ => mem_descendants.2 (rtg_root y), ?_, ?_⟩,
    fun X₁ hX₁ X₂ hX₂ hne => ?_, fun y hy => ?_⟩, fun X hX S hS hL hconn => ?_⟩
  · rcases mem_extColoring.1 hX with ⟨B, hB, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨-, rfl⟩
    · obtain ⟨l, hl⟩ := (hE.1 B hB).2.1
      obtain ⟨hlB, hlL⟩ := Finset.mem_inter.1 hl
      exact ⟨eEmb n l, Finset.mem_inter.2 ⟨mem_extClass.2 (Or.inr ⟨l, hlB, rfl⟩),
        hleafe l (mem_subtreeLeaves.1 hlL).1 (mem_subtreeLeaves.1 hlL).2⟩⟩
    · exact ⟨eEmb n c, Finset.mem_inter.2 ⟨Finset.mem_singleton_self _,
        mem_subtreeLeaves_root.2 (ext_leaf_c hc)⟩⟩
    · exact ⟨xN n, Finset.mem_inter.2 ⟨Finset.mem_singleton_self _,
        mem_subtreeLeaves_root.2 ext_leaf_x⟩⟩
  · rcases mem_extColoring.1 hX with ⟨B, hB, rfl⟩ | ⟨c, -, rfl⟩ | ⟨-, rfl⟩
    · by_cases hvB : v ∈ B
      · have hR := hE.rooted hB hvB
        refine connected_of_rooted ⟨mem_extClass.2 (Or.inl ⟨hvB, Or.inl rfl⟩),
          fun y _ => rtg_root y, fun y hy hyr => ?_⟩
        rcases mem_extClass.1 hy with ⟨-, h | rfl⟩ | ⟨a, ha, rfl⟩
        · exact absurd h hyr
        · exact ⟨rN n, mem_extClass.2 (Or.inl ⟨hvB, Or.inl rfl⟩), ext_child_r_x⟩
        · by_cases hav : a = v
          · subst hav
            exact ⟨rN n, mem_extClass.2 (Or.inl ⟨hvB, Or.inl rfl⟩), ext_child_r_e⟩
          · obtain ⟨p, hp, hpa⟩ := hR.2.2 a ha hav
            exact ⟨eEmb n p, mem_extClass.2 (Or.inr ⟨p, hp, rfl⟩),
              (hP.child_iff (hE.subset hB hp) (hE.subset hB ha)).2 hpa⟩
      · unfold extClass
        rw [ite_eq_right hvB]
        exact hP.connected (fun a ha => hE.subset hB ha) (hE.1 B hB).2.2
    · exact hsingle _
    · exact hsingle _
  · refine Finset.disjoint_left.2 fun y hy₁ hy₂ => hne ?_
    exact extColoring_eq_of_mem hE hX₁ hX₂ hy₁ hy₂
  · have hy' := (mem_subtreeLeaves_root.1 hy)
    rcases fin_cases y with ⟨a, rfl⟩ | rfl | rfl
    · by_cases ha : Relation.ReflTransGen (Child T) v a
      · obtain ⟨B, hB, haB⟩ := hE.2.2 a (mem_subtreeLeaves.2 ⟨ha, (hP.leaf_iff ha).1 hy'⟩)
        exact ⟨extClass v B, mem_extColoring.2 (Or.inl ⟨B, hB, rfl⟩),
          mem_extClass.2 (Or.inr ⟨a, haB, rfl⟩)⟩
      · exact ⟨{eEmb n a}, mem_extColoring.2 (Or.inr (Or.inl ⟨a, ha, rfl⟩)),
          Finset.mem_singleton_self _⟩
    · by_cases hcol : ∃ B ∈ C, v ∈ B
      · obtain ⟨B, hB, hvB⟩ := hcol
        exact ⟨extClass v B, mem_extColoring.2 (Or.inl ⟨B, hB, rfl⟩),
          mem_extClass.2 (Or.inl ⟨hvB, Or.inr rfl⟩)⟩
      · exact ⟨{xN n}, mem_extColoring.2 (Or.inr (Or.inr ⟨hcol, rfl⟩)),
          Finset.mem_singleton_self _⟩
    · exact absurd hy' ext_not_leaf_r
  · rcases mem_extColoring.1 hX with ⟨B, hB, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨-, rfl⟩
    · have hBv : ∀ a ∈ B, Relation.ReflTransGen (Child T) v a := fun a ha => hE.subset hB ha
      have hleafS : ∀ a ∈ B, a ∈ subtreeLeaves T v → eEmb n a ∈ S := fun a ha haL =>
        hL (Finset.mem_inter.2 ⟨mem_extClass.2 (Or.inr ⟨a, ha, rfl⟩),
          hleafe a (hBv a ha) (mem_subtreeLeaves.1 haL).2⟩)
      by_cases hvB : v ∈ B
      · have hxS : xN n ∈ S := hL (Finset.mem_inter.2
          ⟨mem_extClass.2 (Or.inl ⟨hvB, Or.inr rfl⟩), mem_subtreeLeaves_root.2 ext_leaf_x⟩)
        obtain ⟨l, hl⟩ := (hE.1 B hB).2.1
        obtain ⟨hlB, hlL⟩ := Finset.mem_inter.1 hl
        have hlS := hleafS l hlB hlL
        obtain ⟨t, ht⟩ := rooted_of_connected hconn ⟨xN n, hxS⟩
        have htr : t = rN n := by
          rcases mem_extClass.1 (hS ht.1) with ⟨-, h | rfl⟩ | ⟨a, ha, rfl⟩
          · exact h
          · exfalso
            rcases (ht.2.1 _ hlS).cases_head with h | ⟨z, hz, -⟩
            · exact eEmb_ne_x l h.symm
            · exact ext_no_child_x hz
          · exfalso
            obtain ⟨b, -, hb⟩ := (ext_rtg_e_iff (hBv a ha)).1 (ht.2.1 _ hxS)
            exact eEmb_ne_x b hb.symm
        subst htr
        have hvS : eEmb n v ∈ S := ht.anc hlS (rtg_root _) (hP.rtg .refl (hBv l hlB))
        have hsub := hC.2 B hB (B.filter fun a => eEmb n a ∈ S) (Finset.filter_subset _ _)
          (fun a ha => Finset.mem_filter.2 ⟨(Finset.mem_inter.1 ha).1,
            hleafS a (Finset.mem_inter.1 ha).1 (Finset.mem_inter.1 ha).2⟩)
          (fun _ => Finset.mem_filter.2 ⟨hvB, hvS⟩)
          (connected_of_rooted ⟨Finset.mem_filter.2 ⟨hvB, hvS⟩,
            fun a ha => hBv a (Finset.mem_filter.1 ha).1, fun a ha hav => by
              obtain ⟨haB, haS⟩ := Finset.mem_filter.1 ha
              obtain ⟨p, hp, hpa⟩ := ht.2.2 _ haS (eEmb_ne_r a)
              rcases mem_extClass.1 (hS hp) with ⟨-, rfl | rfl⟩ | ⟨q, hq, rfl⟩
              · exact absurd (ext_child_r_e_eq (hBv a haB) hpa) hav
              · exact absurd hpa ext_no_child_x
              · exact ⟨q, Finset.mem_filter.2 ⟨hq, hp⟩,
                  (hP.child_iff (hBv q hq) (hBv a haB)).1 hpa⟩⟩)
        intro y hy
        rcases mem_extClass.1 hy with ⟨-, rfl | rfl⟩ | ⟨a, ha, rfl⟩
        · exact ht.1
        · exact hxS
        · exact (Finset.mem_filter.1 (hsub ha)).2
      · have hX : extClass v B = B.image (eEmb n) := by
          unfold extClass
          rw [ite_eq_right hvB]
        rw [hX] at hS hL ⊢
        have hSeq : (B.filter fun a => eEmb n a ∈ S).image (eEmb n) = S := by
          ext y
          rw [Finset.mem_image]
          constructor
          · rintro ⟨a, ha, rfl⟩
            exact (Finset.mem_filter.1 ha).2
          · intro hy
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hS hy)
            exact ⟨a, Finset.mem_filter.2 ⟨ha, hy⟩, rfl⟩
        have hsub := hC.2 B hB (B.filter fun a => eEmb n a ∈ S) (Finset.filter_subset _ _)
          (fun a ha => Finset.mem_filter.2 ⟨(Finset.mem_inter.1 ha).1,
            hL (Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_inter.1 ha).1,
              hleafe a (hBv a (Finset.mem_inter.1 ha).1)
                (mem_subtreeLeaves.1 (Finset.mem_inter.1 ha).2).2⟩)⟩)
          (fun h => absurd h hvB)
          (ext_rooted_back (fun a ha => hBv a (Finset.mem_filter.1 ha).1)
            (by rw [hSeq]; exact hconn))
        intro y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
        exact (Finset.mem_filter.1 (hsub ha)).2
    · intro y hy
      rw [Finset.mem_singleton.1 hy]
      exact hL (Finset.mem_inter.2 ⟨Finset.mem_singleton_self _,
        mem_subtreeLeaves_root.2 (ext_leaf_c hc)⟩)
    · intro y hy
      rw [Finset.mem_singleton.1 hy]
      exact hL (Finset.mem_inter.2 ⟨Finset.mem_singleton_self _,
        mem_subtreeLeaves_root.2 ext_leaf_x⟩)

private theorem ext_restrict {C : Coloring n} (hC : RootMin T v C) :
    C.image (fun B => B.image (eEmb n)) =
      restrictColoring (extColoring T v C) (descendants (extTree T v) (eEmb n v)) := by
  have hP := (ext_pendant : PendantEmb T v (extTree T v) (eEmb n v) (eEmb n))
  rw [← hP.image]
  ext X
  rw [Finset.mem_image, mem_restrictColoring]
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact ⟨extClass v B, mem_extColoring.2 (Or.inl ⟨B, hB, rfl⟩),
      extClass_inter fun a ha => hC.1.subset hB ha, (hC.1.nonempty hB).image _⟩
  · rintro ⟨Y, hY, rfl, hne⟩
    rcases mem_extColoring.1 hY with ⟨B, hB, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨B, hB, (extClass_inter fun a ha => hC.1.subset hB ha).symm⟩
    · exfalso
      obtain ⟨y, hy⟩ := hne
      obtain ⟨hy1, hy2⟩ := Finset.mem_inter.1 hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy2
      rw [Finset.mem_singleton] at hy1
      exact hc ((eEmb n).injective hy1 ▸ mem_descendants.1 ha)
    · exfalso
      obtain ⟨y, hy⟩ := hne
      obtain ⟨hy1, hy2⟩ := Finset.mem_inter.1 hy
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy2
      exact eEmb_ne_x a (Finset.mem_singleton.1 hy1)

private theorem RootMin.isSemiminimal (hT : IsPhylogenetic T) {C : Coloring n}
    (hC : RootMin T v C) : IsSemiminimal T v C := by
  have hP := (ext_pendant : PendantEmb T v (extTree T v) (eEmb n v) (eEmb n))
  exact ⟨hC.1, n + 2, extTree T v, eEmb n v, eEmb n, extColoring T v C, ext_isPhylogenetic hT,
    eEmb_ne_r v, rfl, hP.image, hP.adj, ext_isMinimal hC, ext_restrict hC⟩

private theorem semimin_iff (hT : IsPhylogenetic T) :
    ∀ v C, IsSemiminimal T v C ↔ RootMin T v C :=
  fun _ _ => ⟨IsSemiminimal.rootMin, RootMin.isSemiminimal hT⟩

end Semiminimal

/-! ### Convex leaf partitions and minimal extensions -/

section LeafPartitions

open Polynomial

variable {n : ℕ} {T : RootedTree n}

/-- A finite partition given by its parts. -/
private def mkFinpartition {β : Type*} [DecidableEq β] {s : Finset β} (Q : Finset (Finset β))
    (hdisj : ∀ X ∈ Q, ∀ Y ∈ Q, X ≠ Y → Disjoint X Y) (hsub : ∀ X ∈ Q, X ⊆ s)
    (hcov : ∀ a ∈ s, ∃ X ∈ Q, a ∈ X) (hne : ∀ X ∈ Q, X.Nonempty) : Finpartition s where
  parts := Q
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 fun X hX Y hY hXY => hdisj X hX Y hY hXY
  sup_parts := by
    ext a
    rw [Finset.mem_sup]
    exact ⟨fun ⟨X, hX, ha⟩ => hsub X hX ha, fun ha => hcov a ha⟩
  bot_notMem := fun h => Finset.not_nonempty_empty (hne ⊥ h)

/-- The leaf trace of an extension, as a partition of the leaves. -/
private noncomputable def tracePart {v : Fin n} {C : Coloring n} (hC : IsExtension T v C) :
    Finpartition (subtreeLeaves T v) :=
  mkFinpartition (C.image fun B => B ∩ subtreeLeaves T v)
    (fun X hX Y hY hXY => by
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hX
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hY
      have hBD : B ≠ D := fun h => hXY (h ▸ rfl)
      exact (hC.2.1 B hB D hD hBD).mono Finset.inter_subset_left Finset.inter_subset_left)
    (fun X hX => by
      obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 hX
      exact Finset.inter_subset_right)
    (fun a ha => by
      obtain ⟨B, hB, haB⟩ := hC.2.2 a ha
      exact ⟨B ∩ subtreeLeaves T v, Finset.mem_image_of_mem _ hB, Finset.mem_inter.2 ⟨haB, ha⟩⟩)
    (fun X hX => by
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hX
      exact (hC.1 B hB).2.1)

private theorem tracePart_parts {v : Fin n} {C : Coloring n} (hC : IsExtension T v C) :
    (tracePart hC).parts = C.image fun B => B ∩ subtreeLeaves T v := rfl

private theorem card_trace {v : Fin n} {C : Coloring n} (hC : IsExtension T v C) :
    (C.image fun B => B ∩ subtreeLeaves T v).card = C.card := by
  refine Finset.card_image_of_injOn fun B hB D hD h => ?_
  obtain ⟨x, hx⟩ := (hC.1 B hB).2.1
  have hx' : x ∈ D ∩ subtreeLeaves T v := by
    have : (fun B => B ∩ subtreeLeaves T v) B = (fun B => B ∩ subtreeLeaves T v) D := h
    simp only at this
    exact this ▸ hx
  exact hC.eq_of_mem hB hD (Finset.mem_inter.1 hx).1 (Finset.mem_inter.1 hx').1

/-- The intersection of two connected sets meeting each other is connected. -/
private theorem connected_inter {B D : Finset (Fin n)} (hB : ConnectedVertices T B)
    (hD : ConnectedVertices T D) (hne : (B ∩ D).Nonempty) : ConnectedVertices T (B ∩ D) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxB, hxD⟩ := Finset.mem_inter.1 hx
  obtain ⟨t₁, ht₁⟩ := rooted_of_connected hB ⟨x, hxB⟩
  obtain ⟨t₂, ht₂⟩ := rooted_of_connected hD ⟨x, hxD⟩
  have key : ∀ {B D : Finset (Fin n)} {t₁ t₂ : Fin n}, Rooted T B t₁ → Rooted T D t₂ →
      x ∈ B → x ∈ D → T.graph.dist T.root t₁ ≤ T.graph.dist T.root t₂ →
      ConnectedVertices T (B ∩ D) := by
    intro B D t₁ t₂ ht₁ ht₂ hxB hxD hle
    have h12 := rtg_of_rtg_rtg (ht₁.2.1 x hxB) (ht₂.2.1 x hxD) hle
    have ht₂B : t₂ ∈ B := ht₁.anc hxB h12 (ht₂.2.1 x hxD)
    refine connected_of_rooted ⟨Finset.mem_inter.2 ⟨ht₂B, ht₂.1⟩,
      fun y hy => ht₂.2.1 y (Finset.mem_inter.1 hy).2, fun y hy hyt => ?_⟩
    obtain ⟨hyB, hyD⟩ := Finset.mem_inter.1 hy
    obtain ⟨p, hp, hpy⟩ := ht₂.2.2 y hyD hyt
    have hyt₁ : y ≠ t₁ := by
      rintro rfl
      exact hyt (rtg_antisymm h12 (ht₂.2.1 y hyD))
    obtain ⟨p', hp', hp'y⟩ := ht₁.2.2 y hyB hyt₁
    rw [child_unique hpy hp'y] at hp
    exact ⟨p', Finset.mem_inter.2 ⟨hp', hp⟩, hp'y⟩
  rcases le_total (T.graph.dist T.root t₁) (T.graph.dist T.root t₂) with h | h
  · exact key ht₁ ht₂ hxB hxD h
  · rw [Finset.inter_comm]
    exact key ht₂ ht₁ hxD hxB h

/-- Minimal extensions with the same leaf trace are equal. -/
private theorem IsMinimal.subset_of_trace {v : Fin n} {C₁ C₂ : Coloring n}
    (h₁ : IsMinimal T v C₁) (h₂ : IsMinimal T v C₂)
    (h : (C₁.image fun B => B ∩ subtreeLeaves T v) = C₂.image fun B => B ∩ subtreeLeaves T v) :
    C₁ ⊆ C₂ := by
  intro B hB
  have : B ∩ subtreeLeaves T v ∈ C₂.image fun B => B ∩ subtreeLeaves T v :=
    h ▸ Finset.mem_image_of_mem _ hB
  obtain ⟨D, hD, hDB⟩ := Finset.mem_image.1 this
  have hne : (B ∩ D).Nonempty := by
    obtain ⟨x, hx⟩ := (h₁.1.1 B hB).2.1
    have hx' : x ∈ D ∩ subtreeLeaves T v := hDB ▸ hx
    exact ⟨x, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx).1, (Finset.mem_inter.1 hx').1⟩⟩
  have hc := connected_inter (h₁.1.1 B hB).2.2 (h₂.1.1 D hD).2.2 hne
  have hBD : B ⊆ B ∩ D := h₁.2 B hB (B ∩ D) Finset.inter_subset_left (fun x hx => by
    have hx' : x ∈ D ∩ subtreeLeaves T v := hDB ▸ hx
    exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx).1, (Finset.mem_inter.1 hx').1⟩) hc
  have hDB' : D ⊆ B ∩ D := h₂.2 D hD (B ∩ D) Finset.inter_subset_right (fun x hx => by
    have hx' : x ∈ B ∩ subtreeLeaves T v := hDB.symm ▸ hx
    exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx').1, (Finset.mem_inter.1 hx).1⟩) hc
  have : B = D := Finset.Subset.antisymm (hBD.trans Finset.inter_subset_right)
    (hDB'.trans Finset.inter_subset_left)
  exact this ▸ hD

/-- Every connected set contains a minimal connected set with the same leaves. -/
private theorem exists_minimal_sub {v : Fin n} {B : Finset (Fin n)} (hB : ConnectedVertices T B) :
    ∃ S ⊆ B, B ∩ subtreeLeaves T v ⊆ S ∧ ConnectedVertices T S ∧
      ∀ S' ⊆ S, S ∩ subtreeLeaves T v ⊆ S' → ConnectedVertices T S' → S ⊆ S' := by
  classical
  obtain ⟨S, hS, hmin⟩ := (B.powerset.filter fun S =>
      B ∩ subtreeLeaves T v ⊆ S ∧ ConnectedVertices T S).exists_min_image Finset.card
    ⟨B, Finset.mem_filter.2 ⟨Finset.mem_powerset_self B, Finset.inter_subset_left, hB⟩⟩
  obtain ⟨hSB, hSL, hSc⟩ := Finset.mem_filter.1 hS
  refine ⟨S, Finset.mem_powerset.1 hSB, hSL, hSc, fun S' hS' hS'L hS'c => ?_⟩
  have hmem : S' ∈ B.powerset.filter fun S =>
      B ∩ subtreeLeaves T v ⊆ S ∧ ConnectedVertices T S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hS'.trans (Finset.mem_powerset.1 hSB)),
      fun x hx => hS'L (Finset.mem_inter.2 ⟨hSL hx, (Finset.mem_inter.1 hx).2⟩), hS'c⟩
  have := hmin S' hmem
  exact (Finset.eq_of_subset_of_card_le hS' this).symm ▸ le_rfl

open Classical in
/-- A minimal connected subset with the same leaves. -/
private noncomputable def shrinkCls (T : RootedTree n) (v : Fin n) (B : Finset (Fin n)) :
    Finset (Fin n) :=
  if h : ConnectedVertices T B then (exists_minimal_sub (v := v) h).choose else B

private theorem shrink_spec {v : Fin n} {B : Finset (Fin n)} (hB : ConnectedVertices T B) :
    shrinkCls T v B ⊆ B ∧ B ∩ subtreeLeaves T v ⊆ shrinkCls T v B ∧
      ConnectedVertices T (shrinkCls T v B) ∧
      ∀ S' ⊆ shrinkCls T v B, shrinkCls T v B ∩ subtreeLeaves T v ⊆ S' → ConnectedVertices T S' →
        shrinkCls T v B ⊆ S' := by
  rw [shrinkCls, dite_eq_left hB]
  exact (exists_minimal_sub hB).choose_spec

private theorem shrink_inter {v : Fin n} {B : Finset (Fin n)} (hB : ConnectedVertices T B) :
    shrinkCls T v B ∩ subtreeLeaves T v = B ∩ subtreeLeaves T v := by
  obtain ⟨h1, h2, -⟩ := shrink_spec (v := v) hB
  refine Finset.Subset.antisymm (Finset.inter_subset_inter_right h1) fun x hx => ?_
  exact Finset.mem_inter.2 ⟨h2 hx, (Finset.mem_inter.1 hx).2⟩

/-- Shrinking every class of an extension gives a minimal extension with the same trace. -/
private theorem IsExtension.shrink_min {v : Fin n} {C : Coloring n} (hC : IsExtension T v C) :
    IsMinimal T v (C.image (shrinkCls T v)) ∧
      ((C.image (shrinkCls T v)).image fun B => B ∩ subtreeLeaves T v) =
        C.image fun B => B ∩ subtreeLeaves T v := by
  have hsp : ∀ B ∈ C, _ := fun B hB => shrink_spec (v := v) (hC.1 B hB).2.2
  refine ⟨⟨⟨fun X hX => ?_, fun X hX Y hY hXY => ?_, fun a ha => ?_⟩,
    fun X hX S hS hL hc => ?_⟩, ?_⟩
  · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hX
    obtain ⟨h1, -, h3, -⟩ := hsp B hB
    refine ⟨h1.trans (hC.1 B hB).1, ?_, h3⟩
    rw [shrink_inter (hC.1 B hB).2.2]
    exact (hC.1 B hB).2.1
  · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hX
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hY
    have hBD : B ≠ D := fun h => hXY (h ▸ rfl)
    exact (hC.2.1 B hB D hD hBD).mono (hsp B hB).1 (hsp D hD).1
  · obtain ⟨B, hB, haB⟩ := hC.2.2 a ha
    exact ⟨shrinkCls T v B, Finset.mem_image_of_mem _ hB,
      (hsp B hB).2.1 (Finset.mem_inter.2 ⟨haB, ha⟩)⟩
  · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hX
    exact (hsp B hB).2.2.2 S hS hL hc
  · rw [Finset.image_image]
    refine Finset.image_congr fun B hB => ?_
    exact shrink_inter (hC.1 B hB).2.2

private theorem count_min_eq (v : Fin n) (k : ℕ) :
    leafColoringCount T v k = ((minSet T v).filter fun C => C.card = k).card := by
  classical
  have hbij : Nat.card {C : Coloring n // C.card = k ∧ IsMinimal T v C} =
      leafColoringCount T v k := by
    refine Nat.card_eq_of_bijective (fun C => ⟨tracePart C.2.2.1, ?_, C.1, C.2.2.1, rfl⟩) ⟨?_, ?_⟩
    · rw [tracePart_parts, card_trace C.2.2.1, C.2.1]
    · rintro ⟨C₁, hk₁, hC₁⟩ ⟨C₂, hk₂, hC₂⟩ h
      have h' : (tracePart hC₁.1).parts = (tracePart hC₂.1).parts := by
        rw [Subtype.mk.injEq] at h
        rw [h]
      rw [tracePart_parts, tracePart_parts] at h'
      exact Subtype.ext (Finset.Subset.antisymm (hC₁.subset_of_trace hC₂ h')
        (hC₂.subset_of_trace hC₁ h'.symm))
    · rintro ⟨P, hk, C₀, hC₀, hP⟩
      obtain ⟨hmin, htr⟩ := hC₀.shrink_min
      refine ⟨⟨C₀.image (shrinkCls T v), ?_, hmin⟩, ?_⟩
      · rw [← card_trace hmin.1, htr, hP, hk]
      · apply Subtype.ext
        apply Finpartition.ext
        change (tracePart hmin.1).parts = P.parts
        rw [tracePart_parts, htr, hP]
  rw [← hbij, natCard_eq, minSet, Finset.filter_filter]
  congr 1
  ext C
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm

/-- The number of convex leaf partitions into `k` blocks is `f_k + h_k`. -/
private theorem leafColoringCount_eq (v : Fin n) (k : ℕ) :
    leafColoringCount T v k = fCount T v k + hCount T v k := by
  have hf : fCount T v k = (cpoly (fSet T v)).coeff k := by
    rw [← F_eq, F]
    exact (coeff_count (v := v) _ (fun _ h => h.1.1) k).symm
  have hh : hCount T v k = (cpoly (hSet T v)).coeff k := by
    rw [← H_eq, H]
    exact (coeff_count (v := v) _ (fun _ h => h.1.1) k).symm
  rw [hf, hh, ← Polynomial.coeff_add, ← cpoly_union (minSet_eq v).2, ← (minSet_eq v).1,
    coeff_cpoly, count_min_eq]

private theorem eval_one_genPoly (v : Fin n) (a : ℕ → ℕ) :
    (generatingPolynomial T v a).eval 1 =
      ∑ k ∈ Finset.range ((subtreeLeaves T v).card + 1), a k := by
  rw [generatingPolynomial, Polynomial.eval_finsetSum]
  simp [Polynomial.eval_monomial]

private theorem leafColoringTotal_eq :
    leafColoringTotal T = (F T T.root).eval 1 + (H T T.root).eval 1 := by
  rw [leafColoringTotal, F, H, eval_one_genPoly, eval_one_genPoly, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => leafColoringCount_eq T.root k

end LeafPartitions

/-! ### Transfer to binary plane trees -/

section Binary

variable {n : ℕ} {T : RootedTree n} {α : Type} [DecidableEq α]

private theorem leafVert_injective : ∀ (t : PlaneTree α) {a b : α} (ha : a ∈ leafFinset t)
    (hb : b ∈ leafFinset t), leafVert t a ha = leafVert t b hb → a = b
  | .leaf x, a, b, ha, hb, _ => by
    simp only [leafFinset, Finset.mem_singleton] at ha hb
    rw [ha, hb]
  | .node l r, a, b, ha, hb, h => by
    rw [leafVert, leafVert] at h
    by_cases hal : a ∈ leafFinset l <;> by_cases hbl : b ∈ leafFinset l
    · simp only [hal, hbl, ↓reduceDIte] at h
      exact leafVert_injective l _ _ (Sum.inl.inj (Sum.inr.inj h))
    · simp only [hal, hbl, ↓reduceDIte] at h
      exact absurd (Sum.inr.inj h) (by simp)
    · simp only [hal, hbl, ↓reduceDIte] at h
      exact absurd (Sum.inr.inj h) (by simp)
    · simp only [hal, hbl, ↓reduceDIte] at h
      exact leafVert_injective r _ _ (Sum.inr.inj (Sum.inr.inj h))

omit [DecidableEq α] in
private theorem pathIn_right_mem {t : PlaneTree α} {S : Finset (Vert t)} {u w : Vert t}
    (h : PathIn t S u w) : w ∈ S := by
  cases h with
  | refl h => exact h
  | step _ _ hw => exact hw

variable (t : PlaneTree α) (e : Vert t ≃ Fin n)

/-- The vertex of a leaf label. -/
private def lv (a : {a // a ∈ leafFinset t}) : Fin n := e (leafVert t a.1 a.2)

/-- The vertices of the leaves with labels in `B`. -/
private def img (B : Finset α) : Finset (Fin n) :=
  ((leafFinset t).attach.filter fun a => a.1 ∈ B).image (lv t e)

/-- The labels of the leaves in `X`. -/
private def pre (X : Finset (Fin n)) : Finset α :=
  ((leafFinset t).attach.filter fun a => lv t e a ∈ X).map (Function.Embedding.subtype _)

variable {t e}

private theorem lv_injective : Function.Injective (lv t e) := fun a b h =>
  Subtype.ext (leafVert_injective t a.2 b.2 (e.injective h))

private theorem mem_img {B : Finset α} {y : Fin n} :
    y ∈ img t e B ↔ ∃ a : {a // a ∈ leafFinset t}, a.1 ∈ B ∧ lv t e a = y := by
  simp [img]

private theorem mem_pre {X : Finset (Fin n)} {a : α} :
    a ∈ pre t e X ↔ ∃ ha : a ∈ leafFinset t, lv t e ⟨a, ha⟩ ∈ X := by
  simp [pre]

private theorem pre_subset (X : Finset (Fin n)) : pre t e X ⊆ leafFinset t := fun _ ha =>
  (mem_pre.1 ha).1

private theorem mem_L (hrep : RepresentsBinary t T e) {y : Fin n} :
    y ∈ subtreeLeaves T T.root ↔ ∃ a, lv t e a = y := by
  rw [← hrep.2.2]
  simp only [Finset.mem_image, Finset.mem_attach, true_and]
  rfl

private theorem img_subset (hrep : RepresentsBinary t T e) (B : Finset α) :
    img t e B ⊆ subtreeLeaves T T.root := fun y hy => by
  obtain ⟨a, -, rfl⟩ := mem_img.1 hy
  exact (mem_L hrep).2 ⟨a, rfl⟩

private theorem img_inj {B₁ B₂ : Finset α} (h₁ : B₁ ⊆ leafFinset t) (h₂ : B₂ ⊆ leafFinset t)
    (h : img t e B₁ = img t e B₂) : B₁ = B₂ := by
  have key : ∀ {B B' : Finset α}, B ⊆ leafFinset t → img t e B = img t e B' → B ⊆ B' := by
    intro B B' hB h a ha
    have : lv t e ⟨a, hB ha⟩ ∈ img t e B' := h ▸ mem_img.2 ⟨⟨a, hB ha⟩, ha, rfl⟩
    obtain ⟨b, hb, hba⟩ := mem_img.1 this
    rw [lv_injective hba] at hb
    exact hb
  exact Finset.Subset.antisymm (key h₁ h) (key h₂ h.symm)

private theorem img_pre (hrep : RepresentsBinary t T e) {X : Finset (Fin n)}
    (hX : X ⊆ subtreeLeaves T T.root) : img t e (pre t e X) = X := by
  ext y
  rw [mem_img]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨_, h⟩ := mem_pre.1 ha
    exact h
  · intro hy
    obtain ⟨a, rfl⟩ := (mem_L hrep).1 (hX hy)
    exact ⟨a, mem_pre.2 ⟨a.2, hy⟩, rfl⟩

/-- The partition of the vertex leaves induced by a partition of the labels. -/
private noncomputable def mapPart (hrep : RepresentsBinary t T e)
    (F : Finpartition (leafFinset t)) : Finpartition (subtreeLeaves T T.root) :=
  mkFinpartition (F.parts.image (img t e))
    (fun X hX Y hY hXY => by
      obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.1 hX
      obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.1 hY
      have hne : B₁ ≠ B₂ := fun h => hXY (h ▸ rfl)
      have hd := F.disjoint hB₁ hB₂ hne
      refine Finset.disjoint_left.2 fun y hy₁ hy₂ => ?_
      obtain ⟨a₁, ha₁, rfl⟩ := mem_img.1 hy₁
      obtain ⟨a₂, ha₂, h⟩ := mem_img.1 hy₂
      rw [lv_injective h] at ha₂
      exact Finset.disjoint_left.1 hd ha₁ ha₂)
    (fun X hX => by
      obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 hX
      exact img_subset hrep B)
    (fun y hy => by
      obtain ⟨a, rfl⟩ := (mem_L hrep).1 hy
      obtain ⟨B, hB, haB⟩ := F.exists_mem a.2
      exact ⟨img t e B, Finset.mem_image_of_mem _ hB, mem_img.2 ⟨a, haB, rfl⟩⟩)
    (fun X hX => by
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hX
      obtain ⟨a, ha⟩ := F.nonempty_of_mem_parts hB
      exact ⟨_, mem_img.2 ⟨⟨a, F.le hB ha⟩, ha, rfl⟩⟩)

private theorem mapPart_parts (hrep : RepresentsBinary t T e)
    (F : Finpartition (leafFinset t)) : (mapPart hrep F).parts = F.parts.image (img t e) := rfl

private theorem mapPart_card (hrep : RepresentsBinary t T e)
    (F : Finpartition (leafFinset t)) : (mapPart hrep F).parts.card = F.parts.card := by
  rw [mapPart_parts]
  exact Finset.card_image_of_injOn fun B₁ hB₁ B₂ hB₂ h => img_inj (F.le hB₁) (F.le hB₂) h

private theorem conn_of_isConnectedSet (hrep : RepresentsBinary t T e) {S : Finset (Vert t)}
    (hS : IsConnectedSet t S) : ConnectedVertices T (S.map e.toEmbedding) := by
  have key : ∀ u w, PathIn t S u w → ∀ (hu : e u ∈ S.map e.toEmbedding)
      (hw : e w ∈ S.map e.toEmbedding),
      (T.graph.induce (S.map e.toEmbedding : Set (Fin n))).Reachable ⟨e u, hu⟩ ⟨e w, hw⟩ := by
    intro u w h
    induction h with
    | refl _ => intro hu hw; rfl
    | @step v w' hp hvw hw' ih =>
      intro hu hw
      have hv : e v ∈ S.map e.toEmbedding := Finset.mem_map_of_mem _ (pathIn_right_mem hp)
      exact (ih hu hv).trans (SimpleGraph.Adj.reachable
        (G := T.graph.induce (S.map e.toEmbedding : Set (Fin n)))
        (u := ⟨e v, hv⟩) (v := ⟨e w', hw⟩) ((hrep.2.1 v w').2 hvw))
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hx
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hy
  exact key u w (hS u hu w hw) hx hy

private theorem isConnectedSet_of_conn (hrep : RepresentsBinary t T e) {D : Finset (Fin n)}
    (hD : ConnectedVertices T D) : IsConnectedSet t (D.map e.symm.toEmbedding) := by
  have hmem : ∀ u, u ∈ D.map e.symm.toEmbedding ↔ e u ∈ D := fun u => by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro h
      exact ⟨e u, h, by simp⟩
  intro u hu w hw
  have hu' := (hmem u).1 hu
  have hw' := (hmem w).1 hw
  have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (hD ⟨e u, hu'⟩ ⟨e w, hw'⟩)
  have : ∀ z : (D : Set (Fin n)), Relation.ReflTransGen (T.graph.induce (D : Set (Fin n))).Adj
      ⟨e u, hu'⟩ z → PathIn t (D.map e.symm.toEmbedding) u (e.symm z) := by
    intro z hz
    induction hz with
    | refl =>
      rw [Equiv.symm_apply_apply]
      exact PathIn.refl u hu
    | @tail b c _ hbc ih =>
      refine PathIn.step ih ((hrep.2.1 _ _).1 ?_) ((hmem _).2 ?_)
      · rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hbc
      · rw [Equiv.apply_symm_apply]
        exact c.2
  have := this _ hr
  rwa [Equiv.symm_apply_apply] at this

private theorem convex_iff (hrep : RepresentsBinary t T e) (F : Finpartition (leafFinset t)) :
    IsConvexPartition t F ↔ IsConvexLeafPartition T T.root (mapPart hrep F) := by
  constructor
  · rintro ⟨S, hS1, hS2, hS3⟩
    have htr : ∀ B (hB : B ∈ F.parts),
        (S B hB).map e.toEmbedding ∩ subtreeLeaves T T.root = img t e B := by
      intro B hB
      ext y
      rw [Finset.mem_inter, mem_img]
      constructor
      · rintro ⟨hy, hyL⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hy
        obtain ⟨a, ha⟩ := (mem_L hrep).1 hyL
        have hua : u = leafVert t a.1 a.2 := e.injective ha.symm
        subst hua
        obtain ⟨B', hB', haB'⟩ := F.exists_mem a.2
        by_cases hBB : B = B'
        · subst hBB
          exact ⟨a, haB', ha⟩
        · exact absurd (hS1 B' hB' a.1 a.2 haB')
            (Finset.disjoint_left.1 (hS3 B hB B' hB' hBB) hu)
      · rintro ⟨a, haB, rfl⟩
        exact ⟨Finset.mem_map_of_mem _ (hS1 B hB a.1 a.2 haB), (mem_L hrep).2 ⟨a, rfl⟩⟩
    refine ⟨F.parts.attach.image fun B => (S B.1 B.2).map e.toEmbedding,
      ⟨fun X hX => ?_, fun X hX Y hY hXY => ?_, fun y hy => ?_⟩, ?_⟩
    · obtain ⟨⟨B, hB⟩, -, rfl⟩ := Finset.mem_image.1 hX
      refine ⟨fun y _ => mem_descendants.2 (rtg_root y), ?_, conn_of_isConnectedSet hrep (hS2 B hB)⟩
      rw [htr B hB]
      obtain ⟨a, ha⟩ := F.nonempty_of_mem_parts hB
      exact ⟨_, mem_img.2 ⟨⟨a, F.le hB ha⟩, ha, rfl⟩⟩
    · obtain ⟨⟨B₁, hB₁⟩, -, rfl⟩ := Finset.mem_image.1 hX
      obtain ⟨⟨B₂, hB₂⟩, -, rfl⟩ := Finset.mem_image.1 hY
      have hne : B₁ ≠ B₂ := by
        rintro rfl
        exact hXY rfl
      exact Finset.disjoint_map _ |>.2 (hS3 B₁ hB₁ B₂ hB₂ hne)
    · obtain ⟨a, rfl⟩ := (mem_L hrep).1 hy
      obtain ⟨B, hB, haB⟩ := F.exists_mem a.2
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨B, hB⟩),
        Finset.mem_map_of_mem _ (hS1 B hB a.1 a.2 haB)⟩
    · rw [mapPart_parts]
      ext X
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
        exact ⟨B, hB, (htr B hB).symm⟩
      · rintro ⟨B, hB, rfl⟩
        exact ⟨_, ⟨B, hB, rfl⟩, htr B hB⟩
  · rintro ⟨C, hC, hCP⟩
    have hch : ∀ B (hB : B ∈ F.parts),
        ∃ D ∈ C, D ∩ subtreeLeaves T T.root = img t e B := by
      intro B hB
      have : img t e B ∈ C.image fun B => B ∩ subtreeLeaves T T.root := by
        rw [hCP, mapPart_parts]
        exact Finset.mem_image_of_mem _ hB
      exact Finset.mem_image.1 this
    choose D hD hDL using hch
    refine ⟨fun B hB => (D B hB).map e.symm.toEmbedding, fun B hB a ha haB => ?_,
      fun B hB => isConnectedSet_of_conn hrep (hC.1 _ (hD B hB)).2.2,
      fun B hB B' hB' hne => ?_⟩
    · have : lv t e ⟨a, ha⟩ ∈ D B hB ∩ subtreeLeaves T T.root := by
        rw [hDL]
        exact mem_img.2 ⟨⟨a, ha⟩, haB, rfl⟩
      exact Finset.mem_map.2 ⟨_, (Finset.mem_inter.1 this).1, by simp [lv]⟩
    · have hDne : D B hB ≠ D B' hB' := by
        intro h
        apply hne
        apply img_inj (F.le hB) (F.le hB')
        rw [← hDL B hB, ← hDL B' hB', h]
      exact Finset.disjoint_map _ |>.2 (hC.2.1 _ (hD B hB) _ (hD B' hB') hDne)

private theorem card_leafFinset (hrep : RepresentsBinary t T e) :
    (leafFinset t).card = (subtreeLeaves T T.root).card := by
  rw [← hrep.2.2]
  exact ((Finset.card_image_of_injective _ (lv_injective (t := t) (e := e))).trans
    (Finset.card_attach)).symm

private theorem convexColoringCount_eq (hrep : RepresentsBinary t T e) (k : ℕ) :
    convexColoringCount t k = leafColoringCount T T.root k := by
  classical
  rw [convexColoringCount, ← Nat.card_eq_fintype_card]
  refine Nat.card_eq_of_bijective (fun F => ⟨mapPart hrep F.1, ?_, ?_⟩) ⟨?_, ?_⟩
  · rw [mapPart_card]
    exact F.2.1
  · exact (convex_iff hrep F.1).1 F.2.2
  · rintro ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩ h
    have h' : (mapPart hrep F₁).parts = (mapPart hrep F₂).parts := by
      rw [Subtype.mk.injEq] at h
      rw [h]
    rw [mapPart_parts, mapPart_parts] at h'
    apply Subtype.ext
    apply Finpartition.ext
    ext B
    constructor
    · intro hB
      obtain ⟨B₂, hB₂, h2⟩ := Finset.mem_image.1 (h' ▸ Finset.mem_image_of_mem (img t e) hB)
      rw [img_inj (F₂.le hB₂) (F₁.le hB) h2] at hB₂
      exact hB₂
    · intro hB
      obtain ⟨B₁, hB₁, h1⟩ := Finset.mem_image.1 (h'.symm ▸ Finset.mem_image_of_mem (img t e) hB)
      rw [img_inj (F₁.le hB₁) (F₂.le hB) h1] at hB₁
      exact hB₁
  · rintro ⟨P, hk, hconv⟩
    let F : Finpartition (leafFinset t) := mkFinpartition (P.parts.image (pre t e))
      (fun X hX Y hY hXY => by
        obtain ⟨X', hX', rfl⟩ := Finset.mem_image.1 hX
        obtain ⟨Y', hY', rfl⟩ := Finset.mem_image.1 hY
        have hne : X' ≠ Y' := fun h => hXY (h ▸ rfl)
        have hd := P.disjoint hX' hY' hne
        refine Finset.disjoint_left.2 fun a ha₁ ha₂ => ?_
        obtain ⟨h₁, h₁'⟩ := mem_pre.1 ha₁
        obtain ⟨_, h₂'⟩ := mem_pre.1 ha₂
        exact Finset.disjoint_left.1 hd h₁' h₂')
      (fun X hX => by
        obtain ⟨X', -, rfl⟩ := Finset.mem_image.1 hX
        exact pre_subset X')
      (fun a ha => by
        obtain ⟨X, hX, haX⟩ := P.exists_mem ((mem_L hrep).2 ⟨⟨a, ha⟩, rfl⟩)
        exact ⟨pre t e X, Finset.mem_image_of_mem _ hX, mem_pre.2 ⟨ha, haX⟩⟩)
      (fun X hX => by
        obtain ⟨X', hX', rfl⟩ := Finset.mem_image.1 hX
        obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hX'
        obtain ⟨a, rfl⟩ := (mem_L hrep).1 (P.le hX' hy)
        exact ⟨a.1, mem_pre.2 ⟨a.2, hy⟩⟩)
    have hFP : mapPart hrep F = P := by
      apply Finpartition.ext
      change (F.parts.image (img t e)) = P.parts
      change ((P.parts.image (pre t e)).image (img t e)) = P.parts
      rw [Finset.image_image]
      ext X
      simp only [Finset.mem_image, Function.comp]
      constructor
      · rintro ⟨X', hX', rfl⟩
        rw [img_pre hrep (P.le hX')]
        exact hX'
      · intro hX
        exact ⟨X, hX, img_pre hrep (P.le hX)⟩
    refine ⟨⟨F, ?_, ?_⟩, ?_⟩
    · rw [← mapPart_card hrep F, hFP, hk]
    · rw [convex_iff hrep F, hFP]
      exact hconv
    · exact Subtype.ext hFP

end Binary

/-! ### Leaves -/

section Leaf

open Polynomial

variable {n : ℕ} {T : RootedTree n}

private theorem leaf_desc {v x : Fin n} (hv : children T v = ∅)
    (hx : Relation.ReflTransGen (Child T) v x) : x = v := by
  rcases rtg_child_cases hx with h | ⟨u, hu, -⟩
  · exact h
  · have : u ∈ children T v := mem_children.2 hu
    rw [hv] at this
    exact absurd this (Finset.notMem_empty u)

private theorem leaf_ext_eq {v : Fin n} {C : Coloring n} (hv : children T v = ∅)
    (hC : IsExtension T v C) : C = {{v}} := by
  have hvL : v ∈ subtreeLeaves T v := mem_subtreeLeaves.2 ⟨.refl, hv⟩
  have hall : ∀ B ∈ C, B = {v} := fun B hB => by
    obtain ⟨x, hx⟩ := hC.nonempty hB
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun y hy => leaf_desc hv (hC.subset hB hy)⟩
    rw [← leaf_desc hv (hC.subset hB hx)]
    exact hx
  obtain ⟨B, hB, -⟩ := hC.2.2 v hvL
  ext B'
  rw [Finset.mem_singleton]
  refine ⟨hall B', fun h => ?_⟩
  rw [h, ← hall B hB]
  exact hB

private theorem leaf_isMinimal {v : Fin n} (hv : children T v = ∅) : IsMinimal T v {{v}} := by
  have hvL : v ∈ subtreeLeaves T v := mem_subtreeLeaves.2 ⟨.refl, hv⟩
  refine ⟨⟨fun B hB => ?_, fun B hB D hD hne => ?_, fun a ha => ?_⟩, fun B hB S hS hL _ => ?_⟩
  · rw [Finset.mem_singleton.1 hB]
    refine ⟨fun x hx => ?_, ⟨v, Finset.mem_inter.2 ⟨Finset.mem_singleton_self v, hvL⟩⟩, ?_⟩
    · rw [Finset.mem_singleton.1 hx]
      exact mem_descendants.2 .refl
    · exact connected_of_rooted ⟨Finset.mem_singleton_self v,
        fun x hx => Finset.mem_singleton.1 hx ▸ .refl,
        fun x hx hne => absurd (Finset.mem_singleton.1 hx) hne⟩
  · rw [Finset.mem_singleton.1 hB, Finset.mem_singleton.1 hD] at hne
    exact absurd rfl hne
  · rw [leaf_desc hv (mem_subtreeLeaves.1 ha).1]
    exact ⟨{v}, Finset.mem_singleton_self _, Finset.mem_singleton_self v⟩
  · rw [Finset.mem_singleton.1 hB] at hL ⊢
    have := hL (Finset.mem_inter.2 ⟨Finset.mem_singleton_self v, hvL⟩)
    exact Finset.singleton_subset_iff.2 this

private theorem leaf_polys {v : Fin n} (hv : children T v = ∅) :
    F T v = X ∧ G T v = 0 ∧ H T v = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have : fSet T v = {{{v}}} := by
      ext C
      rw [mem_fSet, Finset.mem_singleton]
      constructor
      · rintro ⟨hC, -⟩
        exact leaf_ext_eq hv hC.1
      · rintro rfl
        exact ⟨leaf_isMinimal hv, Or.inl hv⟩
    rw [F_eq, this, cpoly, Finset.sum_singleton, Finset.card_singleton, pow_one]
  · have : gSet T v = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun C hC => ?_
      obtain ⟨-, B, -, -, h1⟩ := mem_gSet.1 hC
      rw [hv, Finset.empty_inter, Finset.card_empty] at h1
      exact absurd h1 (by decide)
    rw [G_eq, this, cpoly, Finset.sum_empty]
  · have : hSet T v = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun C hC => ?_
      obtain ⟨hC, hnot⟩ := mem_hSet.1 hC
      obtain ⟨B, hB, hvB⟩ := hC.1.colored_of_leaf hv
      exact hnot B hB hvB
    rw [H_eq, this, cpoly, Finset.sum_empty]

end Leaf

/-- **Generating-function recursion for convex colorings of rooted trees.** A finite
rooted phylogenetic tree may have any number of children at an internal vertex, at least
two. Colors are counted up to renaming. `fCount`, `gCount`, and `hCount` count the minimal
and semiminimal extensions described in the source; a leaf belongs to the first kind by
convention. Their generating polynomials have these counts as coefficients and zero
constant term. The leaf initialization and all three internal-node recurrences hold,
and the root's first and third kinds count convex leaf partitions and their total.

The `G` recurrence is written as a sum of products after clearing its denominators.
The `F` recurrence is written without subtraction over natural coefficients, using
`Polynomial.divX` for division by `x`; the exact-division identity is included explicitly.
Thus the identities also apply when numerical denominators vanish. The final clause
identifies the root counts with the imported binary-tree coloring counts whenever a
binary drawing is realized in this graph model, with distinct leaf labels.

Source: N. Alexeev and M. A. Alekseyev, "Combinatorial scoring of phylogenetic networks",
arXiv:1602.02841 (2016), Lemma 1 and Theorem 2, Section 2.1,
doi:10.48550/arXiv.1602.02841; published in Lecture Notes in Computer Science 9797
(2016), 560–572, doi:10.1007/978-3-319-42634-1_45. -/
public theorem generatingFunction_recursion_and_root_count (n : ℕ) (T : RootedTree n)
    (hT : IsPhylogenetic T) :
    (∀ v k, (F T v).coeff k = fCount T v k ∧ (G T v).coeff k = gCount T v k ∧
      (H T v).coeff k = hCount T v k) ∧
    (∀ v, (F T v).coeff 0 = 0 ∧ (G T v).coeff 0 = 0 ∧ (H T v).coeff 0 = 0) ∧
    (∀ v, X * (F T v + G T v).divX = F T v + G T v) ∧
    (∀ v, children T v = ∅ → F T v = X ∧ G T v = 0 ∧ H T v = 0) ∧
    (∀ v, 2 ≤ (children T v).card →
      H T v = ∏ u ∈ children T v, (F T u + H T u)) ∧
    (∀ v, 2 ≤ (children T v).card →
      G T v = ∑ u ∈ children T v,
        (F T u + G T u) * ∏ w ∈ (children T v).erase u, (F T w + H T w)) ∧
    (∀ v, 2 ≤ (children T v).card →
      F T v + X * H T v + G T v =
        X * ∏ u ∈ children T v, (F T u + H T u + (F T u + G T u).divX)) ∧
    (∀ k, 1 ≤ k → leafColoringCount T T.root k = fCount T T.root k + hCount T T.root k) ∧
    leafColoringTotal T = (F T T.root).eval 1 + (H T T.root).eval 1 ∧
    (∀ (α : Type) [DecidableEq α] (t : PlaneTree α) (e : Vert t ≃ Fin n),
      t.leaves.Nodup → RepresentsBinary t T e →
      (∀ k, 1 ≤ k → convexColoringCount t k = fCount T T.root k + hCount T T.root k) ∧
      convexColoringTotal t = (F T T.root).eval 1 + (H T T.root).eval 1)
    := by
  have hsemi := semimin_iff hT
  have hcF : ∀ v k, (F T v).coeff k = fCount T v k := fun v k =>
    coeff_count (v := v) _ (fun _ h => h.1.1) k
  have hcG : ∀ v k, (G T v).coeff k = gCount T v k := fun v k =>
    coeff_count (v := v) _ (fun _ h => h.1.1) k
  have hcH : ∀ v k, (H T v).coeff k = hCount T v k := fun v k =>
    coeff_count (v := v) _ (fun _ h => h.1.1) k
  have h0 : ∀ v, (F T v).coeff 0 = 0 ∧ (G T v).coeff 0 = 0 ∧ (H T v).coeff 0 = 0 := fun v =>
    ⟨(hcF v 0).trans (count_zero (v := v) _ fun _ h => h.1.1),
      (hcG v 0).trans (count_zero (v := v) _ fun _ h => h.1.1),
      (hcH v 0).trans (count_zero (v := v) _ fun _ h => h.1.1)⟩
  refine ⟨fun v k => ⟨hcF v k, hcG v k, hcH v k⟩, h0, fun v => ?_, fun v hv => leaf_polys hv,
    fun v hv => H_rec hv, fun v hv => G_rec hsemi hv, fun v hv => F_rec hsemi hv,
    fun k _ => leafColoringCount_eq T.root k, leafColoringTotal_eq, ?_⟩
  · have := X_mul_divX_add (F T v + G T v)
    rwa [coeff_add, (h0 v).1, (h0 v).2.1, add_zero, map_zero, add_zero] at this
  · intro α _ t e _ hrep
    refine ⟨fun k _ => by rw [convexColoringCount_eq hrep, leafColoringCount_eq], ?_⟩
    rw [← leafColoringTotal_eq, convexColoringTotal, leafColoringTotal, card_leafFinset hrep]
    exact Finset.sum_congr rfl fun k _ => convexColoringCount_eq hrep k

end WantedExt.Biology.ConvexColoringRecursionWanted
