/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# The labelled-vertex interface of the Lemke–Howson algorithm

This file states the combinatorial interface behind the Lemke–Howson algorithm, abstracted from
the vertices and edges of the two best-response polytopes of a nondegenerate bimatrix game, and
its degree lemma.

A `LemkeHowson.LabeledGraph V K d` is a simple graph on `V` with a set `label v : Finset K` of
labels at every vertex, satisfying the three properties that Pritchard's Theorem 2 gives for the
vertices and edges of a simple `d`-dimensional polytope, with labels in place of binding
inequalities: (a) every vertex has exactly `d` labels; (b) distinct vertices have distinct label
sets; (c) every vertex has exactly `d` neighbours and, for each label `k` of a vertex `v`, a
unique neighbour `w` of `v` with `label w ∩ label v = label v \ {k}` (pivoting). These three
properties are the nondegeneracy hypothesis of the interface. The vertex type need not be finite;
counting arguments over all configurations, such as the parity of the completely labelled ones,
add finiteness themselves.

A `LemkeHowson.LabeledGraphPair K V₁ V₂ m n` consists of labelled graphs of dimensions `m` and `n`
with a common type `K` of `m + n` labels, and an artificial pair of vertices whose labels are,
together, all of `K`. Fix a label `k`. A configuration is a pair `(x, y)` of vertices of the two
graphs such that every label other than `k` is a label of `x` or of `y`; the configuration graph
`configGraph k` is the subgraph of the box product of the two graphs induced on the
configurations, so that two configurations are adjacent when they agree on one side and are
adjacent on the other. The labels of `x` and `y` are kept apart, so a configuration is either
completely labelled (the labels of `x` and `y` are disjoint and together are all of `K`) or has
exactly one label shared by `x` and `y`.

## Main definitions and results

* `LemkeHowson.LabeledGraph` and `LemkeHowson.LabeledGraphPair`: the interface.
* `LemkeHowson.LabeledGraphPair.configurations` and `LemkeHowson.LabeledGraphPair.configGraph`:
  the configurations for a missing label and the graph induced on them.
* `LemkeHowson.LabeledGraphPair.IsCompletelyLabeled.disjoint` and
  `LemkeHowson.LabeledGraphPair.card_inter_eq_one`: a completely labelled pair has disjoint
  labels, and any other configuration has exactly one shared label.
* `LemkeHowson.LabeledGraphPair.degree_configGraph_le_two`,
  `LemkeHowson.LabeledGraphPair.degree_configGraph_eq_one_iff` and
  `LemkeHowson.LabeledGraphPair.degree_configGraph_eq_two_iff`: the degree lemma.
* `LemkeHowson.LabeledGraphPair.degree_configGraph_artificial`: the artificial pair has degree
  one.

## References

* D. Pritchard, *CO 456 Game Theory, Notes 3: The Lemke–Howson Algorithm*, University of
  Waterloo (2008), §1: Theorem 2 (a)–(c), the correspondence between labels and binding
  inequalities, and the proof of Claim 1 (configurations, their adjacency, and their degrees one
  and two).
* C. E. Lemke and J. T. Howson, Jr., "Equilibrium points of bimatrix games", J. SIAM 12 (1964),
  413–423.
-/

namespace MathlibExt.GameTheory.LemkeHowson

open Finset

/-- **Labelled graph of dimension `d`.** A simple graph on `V` with a set `label v` of labels in
`K` at every vertex `v`, satisfying Pritchard's Theorem 2 (a)–(c) for a simple `d`-dimensional
polytope with labels in place of binding inequalities: (a) every vertex has exactly `d` labels;
(b) distinct vertices have distinct label sets; (c) every vertex has exactly `d` neighbours and,
for each label `k` of a vertex `v`, a unique neighbour `w` of `v` with
`label w ∩ label v = label v \ {k}`. -/
structure LabeledGraph (V K : Type*) [DecidableEq K] (d : ℕ) where
  /-- The graph, whose vertices and edges play the roles of the vertices and edges of a simple
  polytope. -/
  graph : SimpleGraph V
  /-- The labels of each vertex, which play the role of its binding inequalities. -/
  label : V → Finset K
  /-- (a) Every vertex has exactly `d` labels. -/
  card_label : ∀ v, (label v).card = d
  /-- (b) Distinct vertices have distinct label sets. -/
  label_injective : Function.Injective label
  /-- (c) Every vertex has exactly `d` neighbours. -/
  encard_neighborSet : ∀ v, (graph.neighborSet v).encard = d
  /-- (c) Pivoting: for each label `k` of a vertex `v`, exactly one neighbour `w` of `v` has as
  labels in common with `v` exactly the labels of `v` other than `k`. -/
  existsUnique_pivot : ∀ v, ∀ k ∈ label v,
    ∃! w, graph.Adj v w ∧ label w ∩ label v = (label v).erase k

/-- **Pair of labelled graphs for the Lemke–Howson algorithm.** Labelled graphs of dimensions `m`
and `n` (`LabeledGraph`) on a common label type `K` with `m + n` elements, together with an
artificial pair of vertices whose labels are, together, all of `K`. -/
structure LabeledGraphPair (K V₁ V₂ : Type*) [Fintype K] [DecidableEq K] (m n : ℕ) where
  /-- There are `m + n` labels. -/
  card_labels : Fintype.card K = m + n
  /-- The labelled graph of dimension `m`. -/
  left : LabeledGraph V₁ K m
  /-- The labelled graph of dimension `n`. -/
  right : LabeledGraph V₂ K n
  /-- The artificial pair of vertices. -/
  artificial : V₁ × V₂
  /-- The labels of the artificial pair are, together, all of `K`. -/
  label_artificial : left.label artificial.1 ∪ right.label artificial.2 = univ

private noncomputable def pivot {V K : Type*} [DecidableEq K] {d : ℕ}
    (G : LabeledGraph V K d) (v : V) (k : K) (hk : k ∈ G.label v) : V :=
  Classical.choose (ExistsUnique.exists (G.existsUnique_pivot v k hk))

private theorem pivot_spec {V K : Type*} [DecidableEq K] {d : ℕ}
    (G : LabeledGraph V K d) (v : V) (k : K) (hk : k ∈ G.label v) :
    G.graph.Adj v (pivot G v k hk) ∧
      G.label (pivot G v k hk) ∩ G.label v = (G.label v).erase k :=
  Classical.choose_spec (ExistsUnique.exists (G.existsUnique_pivot v k hk))

private theorem pivot_inj_of_eq {V K : Type*} [DecidableEq K] {d : ℕ}
    (G : LabeledGraph V K d) (v : V) (i j : K) (hi : i ∈ G.label v) (hj : j ∈ G.label v)
    (h : pivot G v i hi = pivot G v j hj) : i = j := by
  have ei := (pivot_spec G v i hi).2
  have ej := (pivot_spec G v j hj).2
  rw [h] at ei
  have e : (G.label v).erase i = (G.label v).erase j := ei.symm.trans ej
  by_contra hne
  have hmem : i ∈ (G.label v).erase j := Finset.mem_erase.mpr ⟨hne, hi⟩
  rw [← e] at hmem
  exact (Finset.notMem_erase i _) hmem

private theorem exists_pivot_of_adj {V K : Type*} [DecidableEq K] {d : ℕ}
    (G : LabeledGraph V K d) (v w : V) (h : G.graph.Adj v w) :
    ∃ i hi, w = pivot G v i hi := by
  let e : { i // i ∈ G.label v } ↪ V :=
    ⟨fun i => pivot G v i i.2, fun a b hab => Subtype.ext (pivot_inj_of_eq G v _ _ _ _ hab)⟩
  set t : Finset V := (G.label v).attach.map e with ht
  have hcard : t.card = d := by
    rw [ht, Finset.card_map, Finset.card_attach, G.card_label]
  have hsub : ↑t ⊆ G.graph.neighborSet v := by
    intro x hx
    simp only [ht, Finset.mem_coe, Finset.mem_map] at hx
    obtain ⟨a, -, rfl⟩ := hx
    exact (pivot_spec G v a.1 a.2).1
  have hfin : (G.graph.neighborSet v).Finite :=
    Set.finite_of_encard_eq_coe (G.encard_neighborSet v)
  have heq : (↑t : Set V) = G.graph.neighborSet v := by
    apply Set.Finite.eq_of_subset_of_encard_le (Finset.finite_toSet t) hsub
    simp [G.encard_neighborSet, hcard]
  have hwmem : w ∈ (↑t : Set V) := by
    rw [heq]
    exact h
  rw [Finset.mem_coe, ht, Finset.mem_map] at hwmem
  obtain ⟨a, -, rfl⟩ := hwmem
  exact ⟨a.1, a.2, rfl⟩

namespace LabeledGraphPair

variable {K V₁ V₂ : Type*} [Fintype K] [DecidableEq K] {m n : ℕ}
variable (P : LabeledGraphPair K V₁ V₂ m n)

/-- **Almost completely labelled pair.** The pair `c = (x, y)` of vertices of the two graphs is
`k`-almost completely labelled if every label other than `k` is a label of `x` or of `y`. -/
def IsAlmostCompletelyLabeled (k : K) (c : V₁ × V₂) : Prop :=
  univ.erase k ⊆ P.left.label c.1 ∪ P.right.label c.2

/-- **Completely labelled pair.** The pair `c = (x, y)` is completely labelled if the labels of
`x` and `y` are, together, all of `K`. -/
def IsCompletelyLabeled (c : V₁ × V₂) : Prop :=
  P.left.label c.1 ∪ P.right.label c.2 = univ

/-- **Configurations for a missing label.** The `k`-almost completely labelled pairs of vertices
of the two graphs. -/
def configurations (k : K) : Set (V₁ × V₂) :=
  {c | P.IsAlmostCompletelyLabeled k c}

/-- **Configuration graph for a missing label.** The subgraph of the box product of the two
graphs induced on the configurations for the label `k`: two configurations are adjacent when they
agree on one side and their vertices on the other side are adjacent. -/
def configGraph (k : K) : SimpleGraph (P.configurations k) :=
  (P.left.graph □ P.right.graph).induce (P.configurations k)

variable {P}

private theorem union_eq_erase_of_notCL {K V₁ V₂ : Type*} [Fintype K] [DecidableEq K] {m n : ℕ}
    (P : LabeledGraphPair K V₁ V₂ m n) {k : K} {c : V₁ × V₂}
    (hk : P.IsAlmostCompletelyLabeled k c) (hc : ¬ P.IsCompletelyLabeled c) :
    P.left.label c.1 ∪ P.right.label c.2 = univ.erase k := by
  have hlt : (P.left.label c.1 ∪ P.right.label c.2).card < Fintype.card K := by
    have hle : (P.left.label c.1 ∪ P.right.label c.2).card ≤ Fintype.card K :=
      Finset.card_le_univ _
    rcases eq_or_lt_of_le hle with h | h
    · exfalso
      exact hc (Finset.eq_univ_of_card _ h)
    · exact h
  have hcard_erase : (univ.erase k).card = Fintype.card K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ]
  have hle2 : (P.left.label c.1 ∪ P.right.label c.2).card ≤ (univ.erase k).card := by
    omega
  exact (Finset.eq_of_subset_of_card_le hk hle2).symm

private theorem disjoint_of_isCompletelyLabeled {K V₁ V₂ : Type*} [Fintype K] [DecidableEq K]
    {m n : ℕ} (P : LabeledGraphPair K V₁ V₂ m n) {c : V₁ × V₂}
    (h : P.IsCompletelyLabeled c) :
    Disjoint (P.left.label c.1) (P.right.label c.2) := by
  have hu := Finset.card_union_add_card_inter (P.left.label c.1) (P.right.label c.2)
  rw [P.left.card_label, P.right.card_label] at hu
  have hcard : (P.left.label c.1 ∪ P.right.label c.2).card = m + n := by
    have h' : P.left.label c.1 ∪ P.right.label c.2 = univ := h
    rw [h', Finset.card_univ, P.card_labels]
  have hinter : (P.left.label c.1 ∩ P.right.label c.2).card = 0 := by omega
  rw [Finset.disjoint_iff_inter_eq_empty]
  exact Finset.card_eq_zero.mp hinter

private theorem card_inter_of_notCL {K V₁ V₂ : Type*} [Fintype K] [DecidableEq K] {m n : ℕ}
    (P : LabeledGraphPair K V₁ V₂ m n) {k : K} {c : V₁ × V₂}
    (hk : P.IsAlmostCompletelyLabeled k c) (hc : ¬ P.IsCompletelyLabeled c) :
    (P.left.label c.1 ∩ P.right.label c.2).card = 1 := by
  have hunion := union_eq_erase_of_notCL P hk hc
  have hu := Finset.card_union_add_card_inter (P.left.label c.1) (P.right.label c.2)
  rw [P.left.card_label, P.right.card_label, hunion] at hu
  have hcard_erase : (univ.erase k).card = m + n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, P.card_labels]
  have hpos : 0 < m + n := by
    rw [← P.card_labels]
    exact Fintype.card_pos_iff.mpr ⟨k⟩
  omega

private theorem adj_configGraph {K V₁ V₂ : Type*} [Fintype K] [DecidableEq K] {m n : ℕ}
    (P : LabeledGraphPair K V₁ V₂ m n) (k : K) (c d : P.configurations k) :
    (P.configGraph k).Adj c d ↔
      (P.left.graph □ P.right.graph).Adj (c : V₁ × V₂) (d : V₁ × V₂) :=
  SimpleGraph.induce_adj

private theorem dropped_mem_left {K V₁ V₂ : Type*} [Fintype K] [DecidableEq K] {m n : ℕ}
    (P : LabeledGraphPair K V₁ V₂ m n) {k : K} {x x' : V₁} {y : V₂}
    {i : K} (hi : i ∈ P.left.label x)
    (hinter : P.left.label x' ∩ P.left.label x = (P.left.label x).erase i)
    (hconf : P.IsAlmostCompletelyLabeled k (x', y)) (hne : i ≠ k) :
    i ∈ P.right.label y := by
  have hi' : i ∉ P.left.label x' := by
    intro hmem
    have hmem2 : i ∈ P.left.label x' ∩ P.left.label x :=
      Finset.mem_inter.mpr ⟨hmem, hi⟩
    rw [hinter] at hmem2
    exact (Finset.notMem_erase i _) hmem2
  have hmem : i ∈ P.left.label x' ∪ P.right.label y :=
    hconf (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
  rw [Finset.mem_union] at hmem
  cases hmem with
  | inl h => exact absurd h hi'
  | inr h => exact h

private theorem dropped_mem_right {K V₁ V₂ : Type*} [Fintype K] [DecidableEq K] {m n : ℕ}
    (P : LabeledGraphPair K V₁ V₂ m n) {k : K} {x : V₁} {y y' : V₂}
    {j : K} (hj : j ∈ P.right.label y)
    (hinter : P.right.label y' ∩ P.right.label y = (P.right.label y).erase j)
    (hconf : P.IsAlmostCompletelyLabeled k (x, y')) (hne : j ≠ k) :
    j ∈ P.left.label x := by
  have hj' : j ∉ P.right.label y' := by
    intro hmem
    have hmem2 : j ∈ P.right.label y' ∩ P.right.label y :=
      Finset.mem_inter.mpr ⟨hmem, hj⟩
    rw [hinter] at hmem2
    exact (Finset.notMem_erase j _) hmem2
  have hmem : j ∈ P.left.label x ∪ P.right.label y' :=
    hconf (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
  rw [Finset.mem_union] at hmem
  cases hmem with
  | inl h => exact h
  | inr h => exact absurd h hj'

private theorem pivot_config_left {K V₁ V₂ : Type*} [Fintype K] [DecidableEq K] {m n : ℕ}
    (P : LabeledGraphPair K V₁ V₂ m n) {k : K} {x : V₁} {y : V₂}
    (hconf : P.IsAlmostCompletelyLabeled k (x, y))
    (i : K) (hi : i ∈ P.left.label x) (h : i = k ∨ i ∈ P.right.label y) :
    P.IsAlmostCompletelyLabeled k (pivot P.left x i hi, y) := by
  intro t ht
  rw [Finset.mem_erase] at ht
  obtain ⟨htk, -⟩ := ht
  have hmem : t ∈ P.left.label x ∪ P.right.label y :=
    hconf (Finset.mem_erase.mpr ⟨htk, Finset.mem_univ t⟩)
  rw [Finset.mem_union] at hmem ⊢
  cases hmem with
  | inr h => exact Or.inr h
  | inl h =>
    by_cases hti : t = i
    · subst hti
      cases h with
      | inl hkk => exact absurd hkk htk
      | inr hly => exact Or.inr hly
    · have hsub : (P.left.label x).erase i ⊆ P.left.label (pivot P.left x i hi) := by
        have hinter := (pivot_spec P.left x i hi).2
        rw [← hinter]
        exact Finset.inter_subset_left
      exact Or.inl (hsub (Finset.mem_erase.mpr ⟨hti, h⟩))

private theorem pivot_config_right {K V₁ V₂ : Type*} [Fintype K] [DecidableEq K] {m n : ℕ}
    (P : LabeledGraphPair K V₁ V₂ m n) {k : K} {x : V₁} {y : V₂}
    (hconf : P.IsAlmostCompletelyLabeled k (x, y))
    (j : K) (hj : j ∈ P.right.label y) (h : j = k ∨ j ∈ P.left.label x) :
    P.IsAlmostCompletelyLabeled k (x, pivot P.right y j hj) := by
  intro t ht
  rw [Finset.mem_erase] at ht
  obtain ⟨htk, -⟩ := ht
  have hmem : t ∈ P.left.label x ∪ P.right.label y :=
    hconf (Finset.mem_erase.mpr ⟨htk, Finset.mem_univ t⟩)
  rw [Finset.mem_union] at hmem ⊢
  cases hmem with
  | inl h => exact Or.inl h
  | inr h =>
    by_cases htj : t = j
    · subst htj
      cases h with
      | inl hkk => exact absurd hkk htk
      | inr hlx => exact Or.inl hlx
    · have hsub : (P.right.label y).erase j ⊆ P.right.label (pivot P.right y j hj) := by
        have hinter := (pivot_spec P.right y j hj).2
        rw [← hinter]
        exact Finset.inter_subset_left
      exact Or.inr (hsub (Finset.mem_erase.mpr ⟨htj, h⟩))

private theorem degree_eq_one_of_isCompletelyLabeled {K V₁ V₂ : Type*} [Fintype K]
    [DecidableEq K] {m n : ℕ} (P : LabeledGraphPair K V₁ V₂ m n) (k : K)
    (c : P.configurations k) [Fintype ((P.configGraph k).neighborSet c)]
    (hCL : P.IsCompletelyLabeled (c : V₁ × V₂)) :
    (P.configGraph k).degree c = 1 := by
  have hdisj := disjoint_of_isCompletelyLabeled P hCL
  have hkmem : k ∈ P.left.label (c : V₁ × V₂).1 ∪ P.right.label (c : V₁ × V₂).2 := by
    have h' : P.left.label (c : V₁ × V₂).1 ∪ P.right.label (c : V₁ × V₂).2 = univ := hCL
    rw [h']
    exact Finset.mem_univ k
  rw [Finset.mem_union] at hkmem
  cases hkmem with
  | inl hkL =>
    have hkR : k ∉ P.right.label (c : V₁ × V₂).2 :=
      Finset.disjoint_left.mp hdisj hkL
    have hset : (P.configGraph k).neighborSet c =
        {⟨(pivot P.left (c : V₁ × V₂).1 k hkL, (c : V₁ × V₂).2),
          pivot_config_left P c.2 k hkL (Or.inl rfl)⟩} := by
      ext d
      constructor
      · intro hd
        have hadj : (P.left.graph □ P.right.graph).Adj (c : V₁ × V₂) (d : V₁ × V₂) :=
          (adj_configGraph P k c d).mp hd
        rw [SimpleGraph.boxProd_adj] at hadj
        rw [Set.mem_singleton_iff]
        cases hadj with
        | inl hleft =>
          obtain ⟨hadjL, heq⟩ := hleft
          obtain ⟨i, hi, hpx⟩ := exists_pivot_of_adj P.left _ _ hadjL
          have hdval : (d : V₁ × V₂) = ((d : V₁ × V₂).1, (c : V₁ × V₂).2) := by
            rw [heq]
          have hconf : P.IsAlmostCompletelyLabeled k ((d : V₁ × V₂).1, (c : V₁ × V₂).2) := by
            rw [← hdval]
            exact d.2
          have hi_eq : i = k := by
            by_cases h' : i = k
            · exact h'
            · exfalso
              have hmemR := dropped_mem_left P hi
                (by rw [hpx]; exact (pivot_spec P.left _ i hi).2) hconf h'
              exact Finset.disjoint_left.mp hdisj hi hmemR
          subst hi_eq
          apply Subtype.ext
          rw [hdval, hpx]
        | inr hright =>
          obtain ⟨hadjR, heq⟩ := hright
          obtain ⟨j, hj, hpx⟩ := exists_pivot_of_adj P.right _ _ hadjR
          have hdval : (d : V₁ × V₂) = ((c : V₁ × V₂).1, (d : V₁ × V₂).2) := by
            rw [heq]
          have hconf : P.IsAlmostCompletelyLabeled k ((c : V₁ × V₂).1, (d : V₁ × V₂).2) := by
            rw [← hdval]
            exact d.2
          exfalso
          by_cases h' : j = k
          · subst h'
            exact hkR hj
          · have hmemL := dropped_mem_right P hj
              (by rw [hpx]; exact (pivot_spec P.right _ j hj).2) hconf h'
            exact Finset.disjoint_right.mp hdisj hj hmemL
      · intro hd
        rw [Set.mem_singleton_iff] at hd
        subst hd
        rw [SimpleGraph.mem_neighborSet, adj_configGraph, SimpleGraph.boxProd_adj]
        exact Or.inl ⟨(pivot_spec P.left (c : V₁ × V₂).1 k hkL).1, rfl⟩
    rw [← SimpleGraph.ncard_neighborSet, hset]
    exact Set.ncard_singleton _
  | inr hkR =>
    have hkL : k ∉ P.left.label (c : V₁ × V₂).1 :=
      Finset.disjoint_right.mp hdisj hkR
    have hset : (P.configGraph k).neighborSet c =
        {⟨((c : V₁ × V₂).1, pivot P.right (c : V₁ × V₂).2 k hkR),
          pivot_config_right P c.2 k hkR (Or.inl rfl)⟩} := by
      ext d
      constructor
      · intro hd
        have hadj : (P.left.graph □ P.right.graph).Adj (c : V₁ × V₂) (d : V₁ × V₂) :=
          (adj_configGraph P k c d).mp hd
        rw [SimpleGraph.boxProd_adj] at hadj
        rw [Set.mem_singleton_iff]
        cases hadj with
        | inl hleft =>
          obtain ⟨hadjL, heq⟩ := hleft
          obtain ⟨i, hi, hpx⟩ := exists_pivot_of_adj P.left _ _ hadjL
          have hdval : (d : V₁ × V₂) = ((d : V₁ × V₂).1, (c : V₁ × V₂).2) := by
            rw [heq]
          have hconf : P.IsAlmostCompletelyLabeled k ((d : V₁ × V₂).1, (c : V₁ × V₂).2) := by
            rw [← hdval]
            exact d.2
          exfalso
          by_cases h' : i = k
          · subst h'
            exact hkL hi
          · have hmemR := dropped_mem_left P hi
              (by rw [hpx]; exact (pivot_spec P.left _ i hi).2) hconf h'
            exact Finset.disjoint_left.mp hdisj hi hmemR
        | inr hright =>
          obtain ⟨hadjR, heq⟩ := hright
          obtain ⟨j, hj, hpx⟩ := exists_pivot_of_adj P.right _ _ hadjR
          have hdval : (d : V₁ × V₂) = ((c : V₁ × V₂).1, (d : V₁ × V₂).2) := by
            rw [heq]
          have hconf : P.IsAlmostCompletelyLabeled k ((c : V₁ × V₂).1, (d : V₁ × V₂).2) := by
            rw [← hdval]
            exact d.2
          have hj_eq : j = k := by
            by_cases h' : j = k
            · exact h'
            · exfalso
              have hmemL := dropped_mem_right P hj
                (by rw [hpx]; exact (pivot_spec P.right _ j hj).2) hconf h'
              exact Finset.disjoint_right.mp hdisj hj hmemL
          subst hj_eq
          apply Subtype.ext
          rw [hdval, hpx]
      · intro hd
        rw [Set.mem_singleton_iff] at hd
        subst hd
        rw [SimpleGraph.mem_neighborSet, adj_configGraph, SimpleGraph.boxProd_adj]
        exact Or.inr ⟨(pivot_spec P.right (c : V₁ × V₂).2 k hkR).1, rfl⟩
    rw [← SimpleGraph.ncard_neighborSet, hset]
    exact Set.ncard_singleton _

private theorem degree_eq_two_of_not_isCompletelyLabeled {K V₁ V₂ : Type*} [Fintype K]
    [DecidableEq K] {m n : ℕ} (P : LabeledGraphPair K V₁ V₂ m n) (k : K)
    (c : P.configurations k) [Fintype ((P.configGraph k).neighborSet c)]
    (hc : ¬ P.IsCompletelyLabeled (c : V₁ × V₂)) :
    (P.configGraph k).degree c = 2 := by
  have hunion := union_eq_erase_of_notCL P c.2 hc
  have hinter1 := card_inter_of_notCL P c.2 hc
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hinter1
  have hjL : j₀ ∈ P.left.label (c : V₁ × V₂).1 := by
    have hmem : j₀ ∈ P.left.label (c : V₁ × V₂).1 ∩ P.right.label (c : V₁ × V₂).2 := by
      rw [hj₀]
      exact Finset.mem_singleton_self j₀
    exact (Finset.mem_inter.mp hmem).1
  have hjR : j₀ ∈ P.right.label (c : V₁ × V₂).2 := by
    have hmem : j₀ ∈ P.left.label (c : V₁ × V₂).1 ∩ P.right.label (c : V₁ × V₂).2 := by
      rw [hj₀]
      exact Finset.mem_singleton_self j₀
    exact (Finset.mem_inter.mp hmem).2
  have hkL : k ∉ P.left.label (c : V₁ × V₂).1 := by
    intro hmem
    have hmemU : k ∈ P.left.label (c : V₁ × V₂).1 ∪ P.right.label (c : V₁ × V₂).2 :=
      Finset.mem_union.mpr (Or.inl hmem)
    rw [hunion] at hmemU
    exact (Finset.notMem_erase k _) hmemU
  have hkR : k ∉ P.right.label (c : V₁ × V₂).2 := by
    intro hmem
    have hmemU : k ∈ P.left.label (c : V₁ × V₂).1 ∪ P.right.label (c : V₁ × V₂).2 :=
      Finset.mem_union.mpr (Or.inr hmem)
    rw [hunion] at hmemU
    exact (Finset.notMem_erase k _) hmemU
  have hne : (⟨(pivot P.left (c : V₁ × V₂).1 j₀ hjL, (c : V₁ × V₂).2),
        pivot_config_left P c.2 j₀ hjL (Or.inr hjR)⟩ : P.configurations k) ≠
      ⟨((c : V₁ × V₂).1, pivot P.right (c : V₁ × V₂).2 j₀ hjR),
        pivot_config_right P c.2 j₀ hjR (Or.inr hjL)⟩ := by
    intro hcon
    have hval := congrArg (fun p : P.configurations k => (p : V₁ × V₂)) hcon
    have hfst : pivot P.left (c : V₁ × V₂).1 j₀ hjL = (c : V₁ × V₂).1 :=
      congrArg Prod.fst hval
    exact P.left.graph.ne_of_adj (pivot_spec P.left (c : V₁ × V₂).1 j₀ hjL).1 hfst.symm
  have hset : (P.configGraph k).neighborSet c =
      {⟨(pivot P.left (c : V₁ × V₂).1 j₀ hjL, (c : V₁ × V₂).2),
          pivot_config_left P c.2 j₀ hjL (Or.inr hjR)⟩,
        ⟨((c : V₁ × V₂).1, pivot P.right (c : V₁ × V₂).2 j₀ hjR),
          pivot_config_right P c.2 j₀ hjR (Or.inr hjL)⟩} := by
    ext d
    constructor
    · intro hd
      have hadj : (P.left.graph □ P.right.graph).Adj (c : V₁ × V₂) (d : V₁ × V₂) :=
        (adj_configGraph P k c d).mp hd
      rw [SimpleGraph.boxProd_adj] at hadj
      rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      cases hadj with
      | inl hleft =>
        obtain ⟨hadjL, heq⟩ := hleft
        obtain ⟨i, hi, hpx⟩ := exists_pivot_of_adj P.left _ _ hadjL
        have hdval : (d : V₁ × V₂) = ((d : V₁ × V₂).1, (c : V₁ × V₂).2) := by
          rw [heq]
        have hconf : P.IsAlmostCompletelyLabeled k ((d : V₁ × V₂).1, (c : V₁ × V₂).2) := by
          rw [← hdval]
          exact d.2
        have hi_eq : i = j₀ := by
          have hik : i ≠ k := by
            intro hcon
            subst hcon
            exact hkL hi
          have hmemR := dropped_mem_left P hi
            (by rw [hpx]; exact (pivot_spec P.left _ i hi).2) hconf hik
          have hmemI : i ∈ P.left.label (c : V₁ × V₂).1 ∩ P.right.label (c : V₁ × V₂).2 :=
            Finset.mem_inter.mpr ⟨hi, hmemR⟩
          rw [hj₀] at hmemI
          exact Finset.mem_singleton.mp hmemI
        subst hi_eq
        exact Or.inl (Subtype.ext (by rw [hdval, hpx]))
      | inr hright =>
        obtain ⟨hadjR, heq⟩ := hright
        obtain ⟨j, hj, hpx⟩ := exists_pivot_of_adj P.right _ _ hadjR
        have hdval : (d : V₁ × V₂) = ((c : V₁ × V₂).1, (d : V₁ × V₂).2) := by
          rw [heq]
        have hconf : P.IsAlmostCompletelyLabeled k ((c : V₁ × V₂).1, (d : V₁ × V₂).2) := by
          rw [← hdval]
          exact d.2
        have hj_eq : j = j₀ := by
          have hjk : j ≠ k := by
            intro hcon
            subst hcon
            exact hkR hj
          have hmemL := dropped_mem_right P hj
            (by rw [hpx]; exact (pivot_spec P.right _ j hj).2) hconf hjk
          have hmemI : j ∈ P.left.label (c : V₁ × V₂).1 ∩ P.right.label (c : V₁ × V₂).2 :=
            Finset.mem_inter.mpr ⟨hmemL, hj⟩
          rw [hj₀] at hmemI
          exact Finset.mem_singleton.mp hmemI
        subst hj_eq
        exact Or.inr (Subtype.ext (by rw [hdval, hpx]))
    · intro hd
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
      cases hd with
      | inl h =>
        subst h
        rw [SimpleGraph.mem_neighborSet, adj_configGraph, SimpleGraph.boxProd_adj]
        exact Or.inl ⟨(pivot_spec P.left (c : V₁ × V₂).1 j₀ hjL).1, rfl⟩
      | inr h =>
        subst h
        rw [SimpleGraph.mem_neighborSet, adj_configGraph, SimpleGraph.boxProd_adj]
        exact Or.inr ⟨(pivot_spec P.right (c : V₁ × V₂).2 j₀ hjR).1, rfl⟩
  rw [← SimpleGraph.ncard_neighborSet, hset]
  exact Set.ncard_pair hne

/-- **Completely labelled pairs are configurations.** A completely labelled pair is a
configuration for every missing label `k`. -/
theorem IsCompletelyLabeled.mem_configurations {c : V₁ × V₂} (h : P.IsCompletelyLabeled c)
    (k : K) : c ∈ P.configurations k := by
  have h' : P.left.label c.1 ∪ P.right.label c.2 = univ := h
  change univ.erase k ⊆ P.left.label c.1 ∪ P.right.label c.2
  rw [h']
  exact Finset.erase_subset _ _

/-- **A completely labelled pair has disjoint labels.** Since the two label sets have `m` and `n`
elements and their union is all `m + n` labels, they share no label. -/
theorem IsCompletelyLabeled.disjoint {c : V₁ × V₂} (h : P.IsCompletelyLabeled c) :
    Disjoint (P.left.label c.1) (P.right.label c.2) := by
  exact disjoint_of_isCompletelyLabeled P h

/-- **A configuration that is not completely labelled shares exactly one label.** If every label
other than `k` is a label of `x` or of `y` but not every label is, then exactly one label is a
label of both `x` and `y`. -/
theorem card_inter_eq_one {k : K} {c : V₁ × V₂} (hk : P.IsAlmostCompletelyLabeled k c)
    (hc : ¬ P.IsCompletelyLabeled c) : (P.left.label c.1 ∩ P.right.label c.2).card = 1 := by
  exact card_inter_of_notCL P hk hc

variable (P)

/-- **Configuration graphs are locally finite.** Every configuration has finitely many neighbours
in the configuration graph, since every vertex of each of the two graphs has finitely many
neighbours. -/
theorem finite_neighborSet_configGraph (k : K) (c : P.configurations k) :
    ((P.configGraph k).neighborSet c).Finite := by
  have hfinL : (P.left.graph.neighborSet (c : V₁ × V₂).1).Finite :=
    Set.finite_of_encard_eq_coe (P.left.encard_neighborSet _)
  have hfinR : (P.right.graph.neighborSet (c : V₁ × V₂).2).Finite :=
    Set.finite_of_encard_eq_coe (P.right.encard_neighborSet _)
  have hbox : ((P.left.graph □ P.right.graph).neighborSet (c : V₁ × V₂)).Finite := by
    rw [SimpleGraph.neighborSet_boxProd]
    exact (hfinL.prod (Set.finite_singleton _)).union ((Set.finite_singleton _).prod hfinR)
  have heq : (P.configGraph k).neighborSet c =
      Subtype.val ⁻¹' ((P.left.graph □ P.right.graph).neighborSet (c : V₁ × V₂)) := by
    ext d
    simp only [SimpleGraph.mem_neighborSet, Set.mem_preimage]
    exact adj_configGraph P k c d
  rw [heq]
  exact Set.Finite.preimage Subtype.val_injective.injOn hbox

/-- **Degree lemma, upper bound.** Every configuration has at most two neighbours in the
configuration graph (Pritchard, proof of Claim 1). -/
theorem degree_configGraph_le_two (k : K) (c : P.configurations k)
    [Fintype ((P.configGraph k).neighborSet c)] : (P.configGraph k).degree c ≤ 2 := by
  by_cases h : P.IsCompletelyLabeled (c : V₁ × V₂)
  · have h1 := degree_eq_one_of_isCompletelyLabeled P k c h
    omega
  · have h2 := degree_eq_two_of_not_isCompletelyLabeled P k c h
    omega

/-- **Degree lemma, degree one.** A configuration has exactly one neighbour in the configuration
graph if and only if it is completely labelled: the label `k` belongs to exactly one of its two
vertices, and only dropping it from that vertex leads to another configuration (Pritchard, proof
of Claim 1). -/
theorem degree_configGraph_eq_one_iff (k : K) (c : P.configurations k)
    [Fintype ((P.configGraph k).neighborSet c)] :
    (P.configGraph k).degree c = 1 ↔ P.IsCompletelyLabeled c := by
  constructor
  · intro hdeg
    by_contra hc
    have h2 := degree_eq_two_of_not_isCompletelyLabeled P k c hc
    omega
  · intro hCL
    exact degree_eq_one_of_isCompletelyLabeled P k c hCL

/-- **Degree lemma, degree two.** A configuration has exactly two neighbours in the configuration
graph if and only if it is not completely labelled: its vertices share exactly one label, and
dropping it from either vertex leads to another configuration (Pritchard, proof of Claim 1). -/
theorem degree_configGraph_eq_two_iff (k : K) (c : P.configurations k)
    [Fintype ((P.configGraph k).neighborSet c)] :
    (P.configGraph k).degree c = 2 ↔ ¬ P.IsCompletelyLabeled c := by
  constructor
  · intro hdeg hc
    have h1 := degree_eq_one_of_isCompletelyLabeled P k c hc
    omega
  · intro hc
    exact degree_eq_two_of_not_isCompletelyLabeled P k c hc

/-- **The artificial pair has degree one.** For every missing label `k`, the artificial pair is a
configuration with exactly one neighbour in the configuration graph. -/
theorem degree_configGraph_artificial (k : K) (c : P.configurations k)
    (hc : (c : V₁ × V₂) = P.artificial) [Fintype ((P.configGraph k).neighborSet c)] :
    (P.configGraph k).degree c = 1 := by
  apply degree_eq_one_of_isCompletelyLabeled P k c
  rw [hc]
  exact P.label_artificial

end LabeledGraphPair

end MathlibExt.GameTheory.LemkeHowson
