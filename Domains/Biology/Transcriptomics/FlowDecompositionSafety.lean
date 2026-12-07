/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.List
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Excess flow and safe paths in flow decompositions

A flow graph is a finite directed acyclic graph whose arcs carry positive flow, with flow
conserved at every vertex that is neither a source nor a sink. A flow decomposition writes
the flow as a set of weighted source-to-sink paths. A path is `w`-safe if in every flow
decomposition it is a subpath of decomposition paths of total weight at least `w`. This
module proves the excess-flow characterization of `w`-safe paths of Khan, Kortelainen,
Cáceres, Williams and Tomescu, and the incremental update rule for the excess flow.

## Lean conventions

* The vertex set is a finite type `V` and the flow is a function `f : V → V → ℝ`; the arcs are
  the pairs `(u, v)` with `0 < f u v`. A flow graph has `f` nonnegative, so its flow is
  positive on every arc and vanishes off the arcs.
* Paths are lists of vertices; `edges p` lists the pairs of consecutive vertices of `p`.
* The excess flow is defined for lists with at least two vertices; on shorter lists it is `0`.

## Main results

* `exists_flowDecomposition`: every flow graph has a flow decomposition.
* `excessFlow_le_throughWeight`: for a flow graph, a path `P` of the graph with at least two
  vertices and any flow decomposition, the decomposition paths containing `P` have total weight
  at least the excess flow of `P`.
* `exists_throughWeight_le`: for a flow graph and a path `P` of the graph with at least two
  vertices, some flow decomposition gives the paths containing `P` total weight at most the
  larger of the excess flow of `P` and `0`.
* `isWSafe_iff`: for a flow graph, a path `P` of the graph with at least two vertices and
  `w > 0`, the path `P` is `w`-safe if and only if `w` is at most its excess flow.
* `isSafe_iff`: for a flow graph and a path `P` of the graph with at least two vertices, the
  path `P` is safe if and only if its excess flow is positive.
* `excessFlow_eq_sum_sub_outflow`: for any flow and any list with at least two vertices, the
  excess flow is the arc flow along the list minus the outflow of its internal vertices.
* `excessFlow_eq_sum_sub_inflow` and `excessFlow_converging`: for a flow graph and a path of the
  graph with at least two vertices, the excess flow is the arc flow along the path minus the
  inflow of its internal vertices, and it equals the converging formulation.
* `excessFlow_cons`: for a flow graph and a path `u :: v :: Q` of the graph with `Q` nonempty,
  prepending the arc `(u, v)` to `v :: Q` lowers the excess flow by `inflow f v - f u v`.
* `excessFlow_append`: for any flow and any nonempty list `P`, appending the pair `(u, v)` to
  `P ++ [u]` lowers the excess flow by `outflow f u - f u v`.

Source: Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu,
"Safety and Completeness in Flow Decompositions for RNA Assembly", RECOMB 2022,
arXiv:2201.10372, Sections 2 and 3.
-/

@[expose] public section

namespace Domains.Biology.Transcriptomics.FlowDecompositionSafety

open Finset

section Lists

variable {V : Type*}

/-- **Edge list of a vertex sequence.** For a list `[u₁, …, uₖ]` this is the list
`[(u₁, u₂), …, (uₖ₋₁, uₖ)]` of pairs of consecutive entries; it is empty for lists with fewer
than two entries.

Source: Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu,
"Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372, Section 2. -/
def edges : List V → List (V × V)
  | a :: b :: l => (a, b) :: edges (b :: l)
  | _ => []

private lemma edges_cons_cons (a b : V) (l : List V) :
    edges (a :: b :: l) = (a, b) :: edges (b :: l) :=
  rfl

private lemma edges_append_cons (l₁ : List V) (a : V) (l₂ : List V) :
    edges (l₁ ++ a :: l₂) = edges (l₁ ++ [a]) ++ edges (a :: l₂) := by
  induction l₁ with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l' =>
      simp only [List.cons_append] at ih ⊢
      rw [edges_cons_cons, ih, edges_cons_cons, List.cons_append]

private lemma mem_edges_iff {l : List V} {a b : V} :
    (a, b) ∈ edges l ↔ ∃ l₁ l₂, l = l₁ ++ a :: b :: l₂ := by
  induction l with
  | nil =>
    simp only [edges, List.not_mem_nil, false_iff, not_exists]
    intro l₁ l₂ h
    have := congrArg List.length h
    simp at this
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [edges, List.not_mem_nil, false_iff, not_exists]
      intro l₁ l₂ h
      have := congrArg List.length h
      simp at this
      omega
    | cons y l' =>
      rw [edges_cons_cons, List.mem_cons]
      constructor
      · rintro (h | h)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨[], l', rfl⟩
        · obtain ⟨l₁, l₂, e⟩ := ih.mp h
          exact ⟨x :: l₁, l₂, by rw [e]; rfl⟩
      · rintro ⟨l₁, l₂, e⟩
        cases l₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at e
          obtain ⟨rfl, rfl, rfl⟩ := e
          exact Or.inl rfl
        | cons z l₁ =>
          simp only [List.cons_append, List.cons.injEq] at e
          exact Or.inr (ih.mpr ⟨l₁, l₂, e.2⟩)

private lemma infix_pair_iff {l : List V} {a b : V} : [a, b] <:+: l ↔ (a, b) ∈ edges l := by
  rw [mem_edges_iff]
  constructor
  · rintro ⟨s, t, h⟩
    exact ⟨s, t, by rw [← h]; simp⟩
  · rintro ⟨s, t, h⟩
    exact ⟨s, t, by rw [h]; simp⟩

private lemma mem_edges_of_infix {Q L : List V} {e : V × V} (h : Q <:+: L) (he : e ∈ edges Q) :
    e ∈ edges L := by
  obtain ⟨a, b⟩ := e
  obtain ⟨s, t, rfl⟩ := h
  obtain ⟨l₁, l₂, rfl⟩ := mem_edges_iff.mp he
  exact mem_edges_iff.mpr ⟨s ++ l₁, l₂ ++ t, by simp⟩

private lemma mem_of_mem_edges {l : List V} {a b : V} (h : (a, b) ∈ edges l) :
    a ∈ l ∧ b ∈ l := by
  obtain ⟨l₁, l₂, rfl⟩ := mem_edges_iff.mp h
  simp

private lemma map_fst_edges : ∀ l : List V, (edges l).map Prod.fst = l.dropLast
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    rw [edges_cons_cons, List.map_cons, map_fst_edges (b :: l)]
    rfl

private lemma map_snd_edges : ∀ l : List V, (edges l).map Prod.snd = l.tail
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    rw [edges_cons_cons, List.map_cons, map_snd_edges (b :: l)]
    rfl

private lemma rel_of_mem_edges {R : V → V → Prop} {l : List V} (h : l.IsChain R) {a b : V}
    (he : (a, b) ∈ edges l) : R a b := by
  obtain ⟨l₁, l₂, rfl⟩ := mem_edges_iff.mp he
  exact (List.isChain_append_cons_cons.mp h).2.1

private lemma eq_of_mem_edges_of_nodup : ∀ {l : List V}, l.Nodup → ∀ {a b c : V},
    (a, b) ∈ edges l → (a, c) ∈ edges l → b = c
  | [], _, _, _, _, h, _ => by simp [edges] at h
  | [_], _, _, _, _, h, _ => by simp [edges] at h
  | x :: y :: l, hl, a, b, c, hb, hc => by
    rw [edges_cons_cons, List.mem_cons] at hb hc
    have hx : x ∉ y :: l := (List.nodup_cons.mp hl).1
    rcases hb with hb | hb <;> rcases hc with hc | hc
    · obtain ⟨-, rfl⟩ := Prod.mk.inj hb
      obtain ⟨-, rfl⟩ := Prod.mk.inj hc
      rfl
    · obtain ⟨rfl, -⟩ := Prod.mk.inj hb
      exact absurd (mem_of_mem_edges hc).1 hx
    · obtain ⟨rfl, -⟩ := Prod.mk.inj hc
      exact absurd (mem_of_mem_edges hb).1 hx
    · exact eq_of_mem_edges_of_nodup (List.nodup_cons.mp hl).2 hb hc

private lemma nodup_edges : ∀ {l : List V}, l.Nodup → (edges l).Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_nil
  | x :: y :: l, hl => by
    rw [edges_cons_cons, List.nodup_cons]
    refine ⟨fun h => (List.nodup_cons.mp hl).1 (mem_of_mem_edges h).1, ?_⟩
    exact nodup_edges (List.nodup_cons.mp hl).2

private lemma pairwise_transGen_of_isChain {R : V → V → Prop} :
    ∀ {l : List V}, l.IsChain R → l.Pairwise (Relation.TransGen R)
  | [], _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton _ a
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    have ih := pairwise_transGen_of_isChain h.2
    refine List.Pairwise.cons ?_ ih
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact .single h.1
    · exact .head h.1 (List.rel_of_pairwise_cons ih hy)

private lemma transGen_mono {r s : V → V → Prop} (h : ∀ a b, r a b → s a b) {a b : V}
    (hab : Relation.TransGen r a b) : Relation.TransGen s a b := by
  induction hab with
  | single hr => exact .single (h _ _ hr)
  | tail _ hr ih => exact .tail ih (h _ _ hr)

private lemma exists_eq_append_pair {l : List V} (h : 2 ≤ l.length) :
    ∃ l' a b, l = l' ++ [a, b] := by
  match hr : l.reverse, h with
  | b :: a :: r, _ =>
    refine ⟨r.reverse, a, b, ?_⟩
    rw [← List.reverse_reverse l, hr]
    simp
  | [], h => simp at hr; simp [hr] at h
  | [_], h =>
    have := congrArg List.length hr
    simp at this
    omega

end Lists

section Flows

variable {V : Type*} [Fintype V]

/-- **Inflow of a vertex.** `inflow f v = ∑ u, f u v`, the total flow on the arcs into `v`
(the quantity `f_in(v)`).

Source: Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu,
"Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372, Section 2. -/
def inflow (f : V → V → ℝ) (v : V) : ℝ := ∑ u, f u v

/-- **Outflow of a vertex.** `outflow f u = ∑ v, f u v`, the total flow on the arcs out of `u`
(the quantity `f_out(u)`).

Source: Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu,
"Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372, Section 2. -/
def outflow (f : V → V → ℝ) (u : V) : ℝ := ∑ v, f u v

/-- **Arc relation of a flow.** `IsEdge f u v` means `0 < f u v`: the arcs of the flow graph
are the ordered pairs of vertices that carry positive flow.

Source: Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu,
"Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372, Section 2. -/
def IsEdge (f : V → V → ℝ) (u v : V) : Prop := 0 < f u v

/-- **Flow graph.** `IsFlowGraph f` means that `f` is nonnegative, that the arc relation
`IsEdge f` has no directed cycle (no vertex `v` with `Relation.TransGen (IsEdge f) v v`), and
that every vertex `v` with `inflow f v ≠ 0` and `outflow f v ≠ 0` satisfies conservation,
`inflow f v = outflow f v`. A source is a vertex with `inflow f v = 0` and a sink is a vertex
with `outflow f v = 0`.

Source: Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu,
"Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372, Section 2. -/
structure IsFlowGraph (f : V → V → ℝ) : Prop where
  /-- The flow is nonnegative. -/
  nonneg : ∀ u v, 0 ≤ f u v
  /-- The arc relation has no directed cycle. -/
  acyclic : ∀ v, ¬ Relation.TransGen (IsEdge f) v v
  /-- Conservation at every vertex that is neither a source nor a sink. -/
  conservation : ∀ v, inflow f v ≠ 0 → outflow f v ≠ 0 → inflow f v = outflow f v

/-- **Path of a flow graph.** `IsGraphPath f p` means that every pair of consecutive entries
of the list `p` is an arc, `List.IsChain (IsEdge f) p`.

Source: Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu,
"Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372, Section 2. -/
def IsGraphPath (f : V → V → ℝ) (p : List V) : Prop := p.IsChain (IsEdge f)

/-- **Source-to-sink path.** `IsSourceSinkPath f p` means that `p` has at least two vertices,
that it is a path of the flow graph (`IsGraphPath f p`), that its first vertex `s` has
`inflow f s = 0`, and that its last vertex `t` has `outflow f t = 0`.

Source: Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu,
"Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372,
Sections 1 and 2. -/
def IsSourceSinkPath (f : V → V → ℝ) (p : List V) : Prop :=
  2 ≤ p.length ∧ IsGraphPath f p ∧ (∀ s ∈ p.head?, inflow f s = 0) ∧
    ∀ t ∈ p.getLast?, outflow f t = 0

private lemma nodup_of_isGraphPath {f : V → V → ℝ} (hf : IsFlowGraph f) {p : List V}
    (h : IsGraphPath f p) : p.Nodup :=
  (pairwise_transGen_of_isChain h).imp fun {a _} hab => by rintro rfl; exact hf.acyclic a hab

private lemma le_inflow {f : V → V → ℝ} (hf : IsFlowGraph f) (u v : V) : f u v ≤ inflow f v :=
  single_le_sum (f := fun x => f x v) (fun x _ => hf.nonneg x v) (mem_univ u)

private lemma le_outflow {f : V → V → ℝ} (hf : IsFlowGraph f) (u v : V) :
    f u v ≤ outflow f u :=
  single_le_sum (f := fun x => f u x) (fun x _ => hf.nonneg u x) (mem_univ v)

omit [Fintype V] in
private lemma pos_of_mem_edges {f : V → V → ℝ} {p : List V} (hp : IsGraphPath f p) {a b : V}
    (h : (a, b) ∈ edges p) : 0 < f a b :=
  rel_of_mem_edges hp h

variable [DecidableEq V]

/-- **Excess flow of a path.** For a list `P = [u₁, u₂, …, uₖ]` with `k ≥ 2`, the excess flow
is `f u₁ u₂` minus the sum of `f uᵢ v` over all internal vertices `uᵢ` (`2 ≤ i ≤ k - 1`) and
all vertices `v ≠ uᵢ₊₁`. In Lean the inner sum at the pair `(uᵢ, uᵢ₊₁)` is
`∑ v ∈ univ.erase uᵢ₊₁, f uᵢ v`. On lists with fewer than two entries the value is `0`.

Source: Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu,
"Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372,
Section 3, Definition 1 (diverging formulation). -/
def excessFlow (f : V → V → ℝ) : List V → ℝ
  | u₁ :: u₂ :: l =>
    f u₁ u₂ - ((edges (u₂ :: l)).map fun e => ∑ v ∈ univ.erase e.2, f e.1 v).sum
  | _ => 0

private lemma sum_erase_snd (f : V → V → ℝ) (e : V × V) :
    ∑ v ∈ univ.erase e.2, f e.1 v = outflow f e.1 - f e.1 e.2 := by
  rw [sum_erase_eq_sub (mem_univ _)]
  rfl

private lemma sum_erase_fst (f : V → V → ℝ) (e : V × V) :
    ∑ v ∈ univ.erase e.1, f v e.2 = inflow f e.2 - f e.1 e.2 := by
  rw [sum_erase_eq_sub (mem_univ _)]
  rfl

private lemma list_sum_map_sub {α : Type*} (l : List α) (g h : α → ℝ) :
    (l.map fun x => g x - h x).sum = (l.map g).sum - (l.map h).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- **Excess flow as arc flow minus internal outflow.** For every function `f : V → V → ℝ` and
every list `P` with at least two vertices, the excess flow of `P` equals the sum of
`f u v` over the pairs `(u, v)` of consecutive vertices of `P` minus the sum of the outflows of
the internal vertices of `P`, the entries of `P.tail.dropLast`.

Source: Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu,
"Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372,
Section 3, Remark 1. -/
theorem excessFlow_eq_sum_sub_outflow (f : V → V → ℝ) {P : List V} (h2 : 2 ≤ P.length) :
    excessFlow f P =
      ((edges P).map fun e => f e.1 e.2).sum - (P.tail.dropLast.map (outflow f)).sum := by
  match P, h2 with
  | u₁ :: u₂ :: l, _ =>
    simp only [excessFlow, sum_erase_snd, list_sum_map_sub, edges_cons_cons, List.map_cons,
      List.sum_cons, List.tail_cons]
    have : ((edges (u₂ :: l)).map fun e => outflow f e.1) =
        (u₂ :: l).dropLast.map (outflow f) := by
      rw [← map_fst_edges, List.map_map]
      rfl
    rw [this]
    ring

omit [Fintype V] [DecidableEq V] in
private lemma mem_tail_dropLast {P : List V} {x : V} (hx : x ∈ P.tail.dropLast) :
    x ∈ P.tail ∧ x ∈ P.dropLast := by
  match P with
  | [] => simp at hx
  | [_] => simp at hx
  | u₁ :: u₂ :: l =>
    simp only [List.tail_cons] at hx ⊢
    refine ⟨List.dropLast_subset _ hx, ?_⟩
    rw [List.dropLast_cons_cons]
    exact List.mem_cons_of_mem _ hx

/-- **Excess flow as arc flow minus internal inflow.** Let `f` be a flow graph and let `P` be a
path of `f` with at least two vertices. Then the excess flow of `P` equals the sum of `f u v`
over the pairs `(u, v)` of consecutive vertices of `P` minus the sum of the inflows of the
internal vertices of `P`, the entries of `P.tail.dropLast`.

Source: Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu,
"Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372,
Section 3, Remark 1. -/
theorem excessFlow_eq_sum_sub_inflow {f : V → V → ℝ} (hf : IsFlowGraph f) {P : List V}
    (hP : IsGraphPath f P) (h2 : 2 ≤ P.length) :
    excessFlow f P =
      ((edges P).map fun e => f e.1 e.2).sum - (P.tail.dropLast.map (inflow f)).sum := by
  rw [excessFlow_eq_sum_sub_outflow f h2]
  congr 2
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨hxt, hxd⟩ := mem_tail_dropLast hx
  rw [← map_snd_edges, List.mem_map] at hxt
  rw [← map_fst_edges, List.mem_map] at hxd
  obtain ⟨⟨a, x'⟩, ha, rfl⟩ := hxt
  obtain ⟨⟨x'', b⟩, hb, hx''⟩ := hxd
  simp only at hx''
  subst hx''
  have hin : 0 < inflow f x'' := (pos_of_mem_edges hP ha).trans_le (le_inflow hf a x'')
  have hout : 0 < outflow f x'' := (pos_of_mem_edges hP hb).trans_le (le_outflow hf x'' b)
  exact (hf.conservation x'' hin.ne' hout.ne').symm

/-- **Converging formulation of the excess flow.** Let `f` be a flow graph and let
`Q ++ [a, b]` be a path of `f`. Then its excess flow equals `f a b` minus the sum of `f v uᵢ`
over all internal vertices `uᵢ` and all vertices `v ≠ uᵢ₋₁`. In Lean the inner sum at the pair
`(uᵢ₋₁, uᵢ)` is `∑ v ∈ univ.erase uᵢ₋₁, f v uᵢ`, and these pairs are the pairs of consecutive
vertices of `Q ++ [a]`.

Source: Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu,
"Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372,
Section 3, Definition 1 (converging formulation). -/
theorem excessFlow_converging {f : V → V → ℝ} (hf : IsFlowGraph f) {Q : List V} {a b : V}
    (hP : IsGraphPath f (Q ++ [a, b])) :
    excessFlow f (Q ++ [a, b]) =
      f a b - ((edges (Q ++ [a])).map fun e => ∑ v ∈ univ.erase e.1, f v e.2).sum := by
  rw [excessFlow_eq_sum_sub_inflow hf hP (by simp)]
  have he : edges (Q ++ [a, b]) = edges (Q ++ [a]) ++ [(a, b)] := by
    rw [edges_append_cons]
    rfl
  have ht : (Q ++ [a, b]).tail.dropLast = (Q ++ [a]).tail := by
    cases Q with
    | nil => rfl
    | cons q Q =>
      simp only [List.cons_append, List.tail_cons]
      rw [show Q ++ [a, b] = (Q ++ [a]) ++ [b] by simp, List.dropLast_concat]
  rw [he, ht]
  simp only [sum_erase_fst, list_sum_map_sub, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  have : ((edges (Q ++ [a])).map fun e => inflow f e.2) = (Q ++ [a]).tail.map (inflow f) := by
    rw [← map_snd_edges, List.map_map]
    rfl
  rw [this]
  ring

/-- **Prepending an arc to a path.** Let `f` be a flow graph, let `u, v` be vertices and let `Q`
be a nonempty list such that `u :: v :: Q` is a path of `f`. Then prepending the arc `(u, v)`
to the path `v :: Q` lowers its excess flow by `inflow f v - f u v`.

Source: Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu,
"Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372,
Section 3, Lemma 1. -/
theorem excessFlow_cons {f : V → V → ℝ} (hf : IsFlowGraph f) {u v : V} {Q : List V}
    (hP : IsGraphPath f (u :: v :: Q)) (hQ : Q ≠ []) :
    excessFlow f (u :: v :: Q) = excessFlow f (v :: Q) - (inflow f v - f u v) := by
  have hP' : IsGraphPath f (v :: Q) := List.IsChain.tail hP
  have hl : 2 ≤ (v :: Q).length := by
    cases Q with
    | nil => exact absurd rfl hQ
    | cons q Q => simp
  rw [excessFlow_eq_sum_sub_inflow hf hP (by simp), excessFlow_eq_sum_sub_inflow hf hP' hl]
  simp only [edges_cons_cons, List.map_cons, List.sum_cons, List.tail_cons,
    List.dropLast_cons_of_ne_nil hQ]
  ring

/-- **Appending an arc to a path.** For every function `f : V → V → ℝ`, every nonempty list
`P` and all vertices `u, v`, appending the pair `(u, v)` to the list `P ++ [u]` lowers its
excess flow by `outflow f u - f u v`.

Source: Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu,
"Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372,
Section 3, Lemma 1. -/
theorem excessFlow_append (f : V → V → ℝ) {P : List V} (hP : P ≠ []) (u v : V) :
    excessFlow f (P ++ [u, v]) = excessFlow f (P ++ [u]) - (outflow f u - f u v) := by
  obtain ⟨p, P', rfl⟩ := List.exists_cons_of_ne_nil hP
  rw [excessFlow_eq_sum_sub_outflow f (by simp), excessFlow_eq_sum_sub_outflow f (by simp)]
  have he : edges ((p :: P') ++ [u, v]) = edges ((p :: P') ++ [u]) ++ [(u, v)] := by
    rw [edges_append_cons]
    rfl
  rw [he]
  simp only [List.cons_append, List.tail_cons]
  rw [show P' ++ [u, v] = (P' ++ [u]) ++ [v] by simp, List.dropLast_concat,
    List.dropLast_concat]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  ring

end Flows

section Decompositions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Flow decomposition.** A flow decomposition of `f` is a finite set `paths` of lists of
vertices together with a weight function `weight` such that every member of `paths` is a
source-to-sink path (`IsSourceSinkPath f`) of positive weight and, for every pair `(u, v)`,
`f u v` is the sum of `weight p` over the members `p` of `paths` with `(u, v) ∈ edges p`.

Source: Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu,
"Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372,
Sections 1 and 2. -/
structure FlowDecomposition (f : V → V → ℝ) where
  /-- The decomposition paths. -/
  paths : Finset (List V)
  /-- The weights of the decomposition paths. -/
  weight : List V → ℝ
  /-- Every decomposition path has positive weight. -/
  weight_pos : ∀ p ∈ paths, 0 < weight p
  /-- Every decomposition path is a source-to-sink path. -/
  isSourceSinkPath : ∀ p ∈ paths, IsSourceSinkPath f p
  /-- The weights of the paths through each arc add up to its flow. -/
  flow_eq : ∀ u v, f u v = ∑ p ∈ paths with (u, v) ∈ edges p, weight p

/-- **Weight carried along a path.** For a flow decomposition `D` and a list `P`,
`throughWeight D P` is the sum of the weights of the decomposition paths that contain `P` as a
contiguous sublist (`P <:+: p`).

Source: Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu,
"Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372, Section 2. -/
def throughWeight {f : V → V → ℝ} (D : FlowDecomposition f) (P : List V) : ℝ :=
  ∑ p ∈ D.paths with P <:+: p, D.weight p

/-- **`w`-safe path.** `IsWSafe f w P` means that in every flow decomposition `D` of `f` the
decomposition paths containing `P` as a contiguous sublist have total weight at least `w`,
`w ≤ throughWeight D P`.

Source: Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu,
"Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372, Section 2. -/
def IsWSafe (f : V → V → ℝ) (w : ℝ) (P : List V) : Prop :=
  ∀ D : FlowDecomposition f, w ≤ throughWeight D P

/-- **Safe path.** `IsSafe f P` means that `P` is `w`-safe for some `w > 0`.

Source: Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu,
"Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372, Section 2. -/
def IsSafe (f : V → V → ℝ) (P : List V) : Prop :=
  ∃ w, 0 < w ∧ IsWSafe f w P

private def IsWeighting (f : V → V → ℝ) (S : Finset (List V)) (x : List V → ℝ) : Prop :=
  (∀ q ∈ S, 0 ≤ x q) ∧ (∀ q ∈ S, IsSourceSinkPath f q) ∧
    ∀ u v, f u v = ∑ q ∈ S, if (u, v) ∈ edges q then x q else 0

private def wt (S : Finset (List V)) (x : List V → ℝ) (Q : List V) : ℝ :=
  ∑ q ∈ S, if Q <:+: q then x q else 0

private lemma isWeighting_of_decomposition {f : V → V → ℝ} (D : FlowDecomposition f) :
    IsWeighting f D.paths D.weight :=
  ⟨fun q hq => (D.weight_pos q hq).le, D.isSourceSinkPath,
    fun u v => by rw [D.flow_eq u v, sum_filter]⟩

private lemma throughWeight_eq_wt {f : V → V → ℝ} (D : FlowDecomposition f) (P : List V) :
    throughWeight D P = wt D.paths D.weight P := by
  rw [throughWeight, wt, sum_filter]

private lemma wt_pair {f : V → V → ℝ} {S : Finset (List V)} {x : List V → ℝ}
    (hw : IsWeighting f S x) (a b : V) : wt S x [a, b] = f a b := by
  rw [hw.2.2 a b, wt]
  refine sum_congr rfl fun q _ => ?_
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (infix_pair_iff.mp h1) h2
  · exact absurd (infix_pair_iff.mpr h2) h1
  · rfl

omit [DecidableEq V] in
private lemma exists_exit {f : V → V → ℝ} (hf : IsFlowGraph f) {q Q : List V} {a b : V}
    (hq : IsSourceSinkPath f q) (h1 : Q ++ [a] <:+: q) (h2 : ¬ Q ++ [a, b] <:+: q)
    (hab : 0 < f a b) : ∃ v, v ≠ b ∧ (a, v) ∈ edges q := by
  obtain ⟨s, t, rfl⟩ := h1
  cases t with
  | nil =>
    exfalso
    have hl : a ∈ (s ++ (Q ++ [a]) ++ []).getLast? := by simp
    have := hq.2.2.2 a hl
    linarith [le_outflow hf a b]
  | cons v t =>
    refine ⟨v, ?_, mem_edges_iff.mpr ⟨s ++ Q, t, by simp⟩⟩
    rintro rfl
    exact h2 ⟨s, t, by simp⟩

omit [Fintype V] [DecidableEq V] in
private lemma infix_of_infix_append {Q L : List V} {a b : V} (h : Q ++ [a, b] <:+: L) :
    Q ++ [a] <:+: L :=
  (List.IsPrefix.isInfix ⟨[b], by simp⟩).trans h

private lemma wt_sub_le {f : V → V → ℝ} (hf : IsFlowGraph f) {S : Finset (List V)}
    {x : List V → ℝ} (hw : IsWeighting f S x) {Q : List V} {a b : V} (hab : 0 < f a b) :
    wt S x (Q ++ [a]) - (outflow f a - f a b) ≤ wt S x (Q ++ [a, b]) := by
  have hsplit : wt S x (Q ++ [a]) = wt S x (Q ++ [a, b]) +
      ∑ q ∈ S, if Q ++ [a] <:+: q ∧ ¬ Q ++ [a, b] <:+: q then x q else 0 := by
    unfold wt
    rw [← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    by_cases h1 : Q ++ [a, b] <:+: q
    · simp [h1, infix_of_infix_append h1]
    · by_cases h2 : Q ++ [a] <:+: q <;> simp [h1, h2]
  have hle : outflow f a - f a b = ∑ v ∈ univ.erase b, f a v := (sum_erase_snd f (a, b)).symm
  have hleak : (∑ q ∈ S, if Q ++ [a] <:+: q ∧ ¬ Q ++ [a, b] <:+: q then x q else 0) ≤
      outflow f a - f a b := by
    rw [hle]
    calc _ ≤ ∑ q ∈ S, ∑ v ∈ univ.erase b, (if (a, v) ∈ edges q then x q else 0) := by
          refine sum_le_sum fun q hq => ?_
          have hnn : ∀ v ∈ univ.erase b, 0 ≤ (if (a, v) ∈ edges q then x q else 0) :=
            fun v _ => by
              split_ifs
              · exact hw.1 q hq
              · exact le_rfl
          split_ifs with h
          · obtain ⟨v, hvb, hv⟩ := exists_exit hf (hw.2.1 q hq) h.1 h.2 hab
            calc x q = (if (a, v) ∈ edges q then x q else 0) := by simp [hv]
              _ ≤ _ := single_le_sum hnn (mem_erase.mpr ⟨hvb, mem_univ v⟩)
          · exact sum_nonneg hnn
      _ = ∑ v ∈ univ.erase b, f a v := by
          rw [sum_comm]
          exact sum_congr rfl fun v _ => (hw.2.2 a v).symm
  linarith

private lemma excessFlow_le_wt {f : V → V → ℝ} (hf : IsFlowGraph f) {S : Finset (List V)}
    {x : List V → ℝ} (hw : IsWeighting f S x) :
    ∀ {Q : List V}, IsGraphPath f Q → 2 ≤ Q.length → excessFlow f Q ≤ wt S x Q := by
  intro Q
  induction Q using List.reverseRecOn with
  | nil => intro _ h; simp at h
  | append_singleton Q' b ih =>
    intro hQ hlen
    rcases List.eq_nil_or_concat Q' with rfl | ⟨Q0, a, rfl⟩
    · simp at hlen
    · simp only [List.concat_eq_append, List.append_assoc, List.singleton_append] at hQ hlen ⊢
      have hab : 0 < f a b := (List.isChain_append_cons_cons.mp hQ).2.1
      rcases List.eq_nil_or_concat Q0 with rfl | ⟨Q1, c, rfl⟩
      · rw [List.nil_append, wt_pair hw]
        simp [excessFlow, edges]
      · simp only [List.concat_eq_append] at hQ ih ⊢
        have hQ0 : Q1 ++ [c] ≠ [] := by simp
        rw [excessFlow_append f hQ0]
        have hpre : IsGraphPath f (Q1 ++ [c] ++ [a]) :=
          List.IsChain.left_of_append (l₂ := [b]) (by simpa [IsGraphPath] using hQ)
        have h1 := ih hpre (by simp)
        have h2 := wt_sub_le hf hw (Q := Q1 ++ [c]) hab
        simp only [List.append_assoc, List.singleton_append] at h1 h2 ⊢
        linarith

end Decompositions

section Existence

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma exists_forward {f : V → V → ℝ} (hf : IsFlowGraph f) (v : V) :
    ∃ q : List V, IsGraphPath f (v :: q) ∧ ∀ t ∈ (v :: q).getLast?, outflow f t = 0 := by
  have wf : WellFounded (fun w u : V => Relation.TransGen (IsEdge f) u w) := by
    have : IsTrans V (fun w u : V => Relation.TransGen (IsEdge f) u w) :=
      ⟨fun _ _ _ h1 h2 => h2.trans h1⟩
    have : Std.Irrefl (fun w u : V => Relation.TransGen (IsEdge f) u w) :=
      ⟨fun a h => hf.acyclic a h⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  refine wf.induction (C := fun v => ∃ q : List V, IsGraphPath f (v :: q) ∧
    ∀ t ∈ (v :: q).getLast?, outflow f t = 0) v ?_
  intro v ih
  by_cases h0 : outflow f v = 0
  · exact ⟨[], List.isChain_singleton v, by simp [h0]⟩
  · obtain ⟨w, hw⟩ : ∃ w, 0 < f v w := by
      by_contra hcon
      push Not at hcon
      exact h0 (le_antisymm (sum_nonpos fun w _ => hcon w)
        (sum_nonneg fun w _ => hf.nonneg v w))
    obtain ⟨q, hq, hlast⟩ := ih w (Relation.TransGen.single hw)
    refine ⟨w :: q, List.isChain_cons_cons.mpr ⟨hw, hq⟩, ?_⟩
    simpa using hlast

omit [DecidableEq V] in
private lemma exists_backward {f : V → V → ℝ} (hf : IsFlowGraph f) (v : V) :
    ∃ q : List V, IsGraphPath f (q ++ [v]) ∧ ∀ s ∈ (q ++ [v]).head?, inflow f s = 0 := by
  have wf : WellFounded (fun w u : V => Relation.TransGen (IsEdge f) w u) := by
    have : IsTrans V (fun w u : V => Relation.TransGen (IsEdge f) w u) :=
      ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
    have : Std.Irrefl (fun w u : V => Relation.TransGen (IsEdge f) w u) :=
      ⟨fun a h => hf.acyclic a h⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  refine wf.induction (C := fun v => ∃ q : List V, IsGraphPath f (q ++ [v]) ∧
    ∀ s ∈ (q ++ [v]).head?, inflow f s = 0) v ?_
  intro v ih
  by_cases h0 : inflow f v = 0
  · exact ⟨[], List.isChain_singleton v, by simp [h0]⟩
  · obtain ⟨u, hu⟩ : ∃ u, 0 < f u v := by
      by_contra hcon
      push Not at hcon
      exact h0 (le_antisymm (sum_nonpos fun u _ => hcon u)
        (sum_nonneg fun u _ => hf.nonneg u v))
    obtain ⟨q, hq, hhead⟩ := ih u (Relation.TransGen.single hu)
    refine ⟨q ++ [u], ?_, ?_⟩
    · rw [IsGraphPath, List.isChain_append]
      exact ⟨hq, List.isChain_singleton v, by simpa [IsEdge] using hu⟩
    · rwa [List.head?_append_of_ne_nil _ (by simp : q ++ [u] ≠ [])]

private def pin (p : List V) (h : V) : ℝ := ∑ a, ((edges p).count (a, h) : ℝ)

private def pout (p : List V) (h : V) : ℝ := ∑ b, ((edges p).count (h, b) : ℝ)

private lemma pin_cons_cons (x y : V) (r : List V) (h : V) :
    pin (x :: y :: r) h = (if y = h then 1 else 0) + pin (y :: r) h := by
  unfold pin
  rw [edges_cons_cons]
  simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, sum_add_distrib]
  rw [add_comm]
  congr 1
  rw [sum_eq_single x]
  · simp
  · intro a _ hax
    simp [Prod.ext_iff, Ne.symm hax]
  · simp

private lemma pout_cons_cons (x y : V) (r : List V) (h : V) :
    pout (x :: y :: r) h = (if x = h then 1 else 0) + pout (y :: r) h := by
  unfold pout
  rw [edges_cons_cons]
  simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, sum_add_distrib]
  rw [add_comm]
  congr 1
  rw [sum_eq_single y]
  · simp
  · intro b _ hby
    simp [Prod.ext_iff, Ne.symm hby]
  · simp

private lemma pin_sub_pout : ∀ (p : List V), 2 ≤ p.length → ∀ h : V,
    pin p h - pout p h = (if h ∈ p.getLast? then 1 else 0) - (if h ∈ p.head? then 1 else 0)
  | x :: y :: r, _, h => by
    rw [pin_cons_cons, pout_cons_cons]
    cases r with
    | nil => simp [pin, pout, edges]
    | cons z r =>
      have ih := pin_sub_pout (y :: z :: r) (by simp) h
      have hl : (x :: y :: z :: r).getLast? = (y :: z :: r).getLast? := by simp
      rw [hl]
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ih ⊢
      linarith

/-- **Existence of flow decompositions.** Every flow graph `f` (`IsFlowGraph f`) has a flow
decomposition.

Source: Ravindra K. Ahuja, Thomas L. Magnanti, James B. Orlin, "Network Flows: Theory,
Algorithms, and Applications", Prentice Hall, 1993 (path decomposition of flows), cited for this
fact in Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu,
"Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372,
Section 2. -/
theorem exists_flowDecomposition {f : V → V → ℝ} (hf : IsFlowGraph f) :
    Nonempty (FlowDecomposition f) := by
  suffices H : ∀ n (g : V → V → ℝ), IsFlowGraph g →
      (univ.filter fun e : V × V => 0 < g e.1 e.2).card = n → Nonempty (FlowDecomposition g) from
    H _ f hf rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hf hn
  by_cases hE : ∃ u v, 0 < f u v
  swap
  · push Not at hE
    exact ⟨⟨∅, fun _ => 0, by simp, by simp,
      fun u v => by simpa using le_antisymm (hE u v) (hf.nonneg u v)⟩⟩
  obtain ⟨u, v, huv⟩ := hE
  obtain ⟨qb, hqb, hsrc⟩ := exists_backward hf u
  obtain ⟨qf, hqf, hsnk⟩ := exists_forward hf v
  set p := qb ++ u :: v :: qf with hp_def
  have hpath : IsGraphPath f p := by
    rw [hp_def, IsGraphPath, List.isChain_append_cons_cons]
    exact ⟨hqb, huv, hqf⟩
  have hp : IsSourceSinkPath f p := by
    refine ⟨by simp only [hp_def, List.length_append, List.length_cons]; omega, hpath, ?_, ?_⟩
    · intro s hs
      apply hsrc s
      have : (qb ++ u :: v :: qf).head? = (qb ++ [u]).head? := by cases qb <;> simp
      rwa [hp_def, this] at hs
    · intro t ht
      apply hsnk t
      have : (qb ++ u :: v :: qf).getLast? = (v :: qf).getLast? := by
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons]
      rwa [hp_def, this] at ht
  have hnodup := nodup_of_isGraphPath hf hpath
  have hne : (edges p).toFinset.Nonempty :=
    ⟨(u, v), List.mem_toFinset.mpr (mem_edges_iff.mpr ⟨qb, qf, rfl⟩)⟩
  set δ := (edges p).toFinset.inf' hne (fun e => f e.1 e.2) with hδ_def
  have hδpos : 0 < δ :=
    (lt_inf'_iff _).mpr fun e he => pos_of_mem_edges hpath (List.mem_toFinset.mp he)
  have hδle : ∀ e ∈ edges p, δ ≤ f e.1 e.2 := fun e he => inf'_le _ (List.mem_toFinset.mpr he)
  obtain ⟨e₀, he₀, he₀δ⟩ := exists_mem_eq_inf' hne (fun e => f e.1 e.2)
  have hcount : ∀ e, ((edges p).count e : ℝ) = if e ∈ edges p then 1 else 0 := by
    intro e
    split_ifs with he
    · rw [List.count_eq_one_of_mem (nodup_edges hnodup) he]
      simp
    · rw [List.count_eq_zero_of_not_mem he]
      simp
  set g : V → V → ℝ := fun a b => f a b - δ * ((edges p).count (a, b) : ℝ) with hg_def
  have hg_le : ∀ a b, g a b ≤ f a b := fun a b => by
    have : (0 : ℝ) ≤ (edges p).count (a, b) := Nat.cast_nonneg _
    simp only [hg_def]
    nlinarith
  have hg_nonneg : ∀ a b, 0 ≤ g a b := fun a b => by
    simp only [hg_def]
    rw [hcount]
    split_ifs with h
    · linarith [hδle _ h]
    · linarith [hf.nonneg a b]
  have hgin : ∀ h, inflow g h = inflow f h - δ * pin p h := fun h => by
    simp only [inflow, hg_def, pin, sum_sub_distrib, mul_sum]
  have hgout : ∀ h, outflow g h = outflow f h - δ * pout p h := fun h => by
    simp only [outflow, hg_def, pout, sum_sub_distrib, mul_sum]
  have hdiff := pin_sub_pout p hp.1
  have hin_le : ∀ h, inflow g h ≤ inflow f h := fun h => sum_le_sum fun a _ => hg_le a h
  have hout_le : ∀ h, outflow g h ≤ outflow f h := fun h => sum_le_sum fun b _ => hg_le h b
  have hin_nn : ∀ h, 0 ≤ inflow g h := fun h => sum_nonneg fun a _ => hg_nonneg a h
  have hout_nn : ∀ h, 0 ≤ outflow g h := fun h => sum_nonneg fun b _ => hg_nonneg h b
  have hgflow : IsFlowGraph g := by
    refine ⟨hg_nonneg, fun w hw => hf.acyclic w
      (transGen_mono (fun a b (h : IsEdge g a b) => lt_of_lt_of_le h (hg_le a b)) hw), ?_⟩
    intro h hin hout
    have hin' : inflow f h ≠ 0 := fun h0 => hin (le_antisymm (h0 ▸ hin_le h) (hin_nn h))
    have hout' : outflow f h ≠ 0 := fun h0 => hout (le_antisymm (h0 ▸ hout_le h) (hout_nn h))
    have hcons := hf.conservation h hin' hout'
    have hnh : h ∉ p.head? := fun hh => hin' (hp.2.2.1 h hh)
    have hnl : h ∉ p.getLast? := fun hh => hout' (hp.2.2.2 h hh)
    have := hdiff h
    simp only [hnh, hnl, ite_false, sub_self] at this
    have hpp : pin p h = pout p h := by linarith
    rw [hgin, hgout, hcons, hpp]
  have hcard : (univ.filter fun e : V × V => 0 < g e.1 e.2).card < n := by
    rw [← hn]
    apply card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨e₀, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        linarith
      · simp only [mem_filter, mem_univ, true_and, not_lt, hg_def]
        rw [hcount]
        simp only [List.mem_toFinset.mp he₀, ite_true]
        linarith
    · intro e he
      simp only [mem_filter, mem_univ, true_and] at he ⊢
      exact lt_of_lt_of_le he (hg_le _ _)
  obtain ⟨D'⟩ := ih _ hcard g hgflow rfl
  have hD' : ∀ q ∈ D'.paths, IsSourceSinkPath f q := by
    intro q hq
    obtain ⟨hlen, hch, hsq, htq⟩ := D'.isSourceSinkPath q hq
    refine ⟨hlen, hch.imp fun a b h => lt_of_lt_of_le h (hg_le a b), ?_, ?_⟩
    · intro s' hs'
      obtain ⟨s'', w, rest, rfl⟩ : ∃ a b l, q = a :: b :: l := by
        match q, hlen with
        | a :: b :: l, _ => exact ⟨a, b, l, rfl⟩
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hs'
      subst hs'
      have hw : 0 < g s'' w := (List.isChain_cons_cons.mp hch).1
      have houtg : 0 < outflow g s'' :=
        lt_of_lt_of_le hw (single_le_sum (f := fun b => g s'' b)
          (fun b _ => hg_nonneg s'' b) (mem_univ w))
      have houtf : 0 < outflow f s'' := lt_of_lt_of_le houtg (hout_le s'')
      by_contra hne
      have hcons := hf.conservation s'' hne houtf.ne'
      have h0 := hsq s'' (by simp)
      by_cases hl : s'' ∈ p.getLast?
      · exact houtf.ne' (hp.2.2.2 s'' hl)
      · by_cases hh : s'' ∈ p.head?
        · exact hne (hp.2.2.1 s'' hh)
        · have := hdiff s''
          simp only [hl, hh, ite_false, sub_self] at this
          have hpp : pin p s'' = pout p s'' := by linarith
          rw [hgin, hpp] at h0
          rw [hgout] at houtg
          linarith
    · intro t' ht'
      obtain ⟨l', z, t, rfl⟩ := exists_eq_append_pair hlen
      have htt : t' = t := by simpa using ht'.symm
      subst htt
      have hz : 0 < g z t' :=
        rel_of_mem_edges hch (mem_edges_iff.mpr ⟨l', [], by simp⟩)
      have hing : 0 < inflow g t' :=
        lt_of_lt_of_le hz (single_le_sum (f := fun a => g a t')
          (fun a _ => hg_nonneg a t') (mem_univ z))
      have hinf : 0 < inflow f t' := lt_of_lt_of_le hing (hin_le t')
      by_contra hne
      have hcons := hf.conservation t' hinf.ne' hne
      have h0 := htq t' ht'
      by_cases hh : t' ∈ p.head?
      · exact hinf.ne' (hp.2.2.1 t' hh)
      · by_cases hl : t' ∈ p.getLast?
        · exact hne (hp.2.2.2 t' hl)
        · have := hdiff t'
          simp only [hl, hh, ite_false, sub_self] at this
          have hpp : pin p t' = pout p t' := by linarith
          rw [hgout, ← hpp] at h0
          rw [hgin] at hing
          linarith
  refine ⟨⟨insert p D'.paths,
    fun q => (if q ∈ D'.paths then D'.weight q else 0) + (if q = p then δ else 0), ?_, ?_, ?_⟩⟩
  · intro q hq
    have h1 : 0 ≤ (if q ∈ D'.paths then D'.weight q else 0) := by
      split_ifs with h
      · exact (D'.weight_pos _ h).le
      · exact le_rfl
    rcases mem_insert.mp hq with rfl | hq
    · simp only [ite_true]
      linarith
    · have := D'.weight_pos q hq
      simp only [hq, ite_true]
      split_ifs <;> linarith
  · intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hp
    · exact hD' q hq
  · intro a b
    rw [sum_filter]
    have e1 : (∑ q ∈ insert p D'.paths,
        if (a, b) ∈ edges q then (if q ∈ D'.paths then D'.weight q else 0) else 0) =
        ∑ q ∈ D'.paths with (a, b) ∈ edges q, D'.weight q := by
      rw [sum_filter, ← sum_subset (subset_insert p D'.paths)]
      · exact sum_congr rfl fun q hq => by simp [hq]
      · intro q _ hq
        simp [hq]
    have e2 : (∑ q ∈ insert p D'.paths, if (a, b) ∈ edges q then (if q = p then δ else 0) else 0)
        = δ * ((edges p).count (a, b) : ℝ) := by
      rw [hcount]
      rw [sum_eq_single p]
      · split_ifs <;> simp
      · intro q _ hqp
        simp [hqp]
      · intro hp'
        exact absurd (mem_insert_self p D'.paths) hp'
    have e3 : (∑ q ∈ insert p D'.paths, if (a, b) ∈ edges q then
        ((if q ∈ D'.paths then D'.weight q else 0) + (if q = p then δ else 0)) else 0) =
        (∑ q ∈ insert p D'.paths,
          if (a, b) ∈ edges q then (if q ∈ D'.paths then D'.weight q else 0) else 0) +
        ∑ q ∈ insert p D'.paths, if (a, b) ∈ edges q then (if q = p then δ else 0) else 0 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun q _ => by split_ifs <;> simp
    rw [e3, e1, e2, ← D'.flow_eq a b]
    simp only [hg_def]
    ring

end Existence

section Characterization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lower bound on the weight carried along a path.** Let `f` be a flow graph, let `P` be a
path of `f` with at least two vertices and let `D` be a flow decomposition of `f`. Then the
decomposition paths containing `P` as a contiguous sublist have total weight at least the
excess flow of `P`.

Source: Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu,
"Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372,
Section 3, Theorem 1 and its proof. -/
theorem excessFlow_le_throughWeight {f : V → V → ℝ} (hf : IsFlowGraph f) {P : List V}
    (hP : IsGraphPath f P) (h2 : 2 ≤ P.length) (D : FlowDecomposition f) :
    excessFlow f P ≤ throughWeight D P := by
  rw [throughWeight_eq_wt]
  exact excessFlow_le_wt hf (isWeighting_of_decomposition D) hP h2

private noncomputable def allPaths (f : V → V → ℝ) : Finset (List V) := by
  classical
  exact (List.finite_length_le V (Fintype.card V)).toFinset.filter (IsSourceSinkPath f)

omit [DecidableEq V] in
private lemma mem_allPaths {f : V → V → ℝ} (hf : IsFlowGraph f) {q : List V} :
    q ∈ allPaths f ↔ IsSourceSinkPath f q := by
  classical
  unfold allPaths
  rw [mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨(nodup_of_isGraphPath hf h.2.1).length_le_card, h⟩⟩

private def pot (P : List V) (S : Finset (List V)) (x : List V → ℝ) : ℝ :=
  ∑ j ∈ range (P.length + 1), wt S x (P.take j)

omit [Fintype V] in
private lemma sum_ite_update {S : Finset (List V)} (x : List V → ℝ) (δ : ℝ)
    {X Y X' Y' : List V} (hX : X ∈ S) (hY : Y ∈ S) (hX' : X' ∈ S) (hY' : Y' ∈ S)
    (c : List V → Prop) [DecidablePred c] :
    (∑ q ∈ S, if c q then x q + δ * ((if q = X' then 1 else 0) + (if q = Y' then 1 else 0) -
      (if q = X then 1 else 0) - (if q = Y then 1 else 0)) else 0) =
    (∑ q ∈ S, if c q then x q else 0) + δ * ((if c X' then 1 else 0) + (if c Y' then 1 else 0) -
      (if c X then 1 else 0) - (if c Y then 1 else 0)) := by
  have key : ∀ A ∈ S, (∑ q ∈ S, if c q then (if q = A then (1 : ℝ) else 0) else 0) =
      if c A then 1 else 0 := by
    intro A hA
    rw [sum_eq_single A]
    · simp
    · intro q _ hq
      simp [hq]
    · intro h
      exact absurd hA h
  rw [sum_congr rfl fun q _ => (show (if c q then x q + δ * ((if q = X' then (1 : ℝ) else 0) +
      (if q = Y' then 1 else 0) - (if q = X then 1 else 0) - (if q = Y then 1 else 0)) else 0) =
      (if c q then x q else 0) + δ * ((if c q then (if q = X' then 1 else 0) else 0) +
      (if c q then (if q = Y' then 1 else 0) else 0) -
      (if c q then (if q = X then 1 else 0) else 0) -
      (if c q then (if q = Y then 1 else 0) else 0)) by split_ifs <;> ring)]
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_add_distrib,
    key X' hX', key Y' hY', key X hX, key Y hY]

omit [DecidableEq V] in
private lemma isSourceSinkPath_splice {f : V → V → ℝ} {x₁ x₂ y₁ y₂ : List V} {a b v : V}
    (hX : IsSourceSinkPath f (x₁ ++ a :: b :: x₂)) (hY : IsSourceSinkPath f (y₁ ++ a :: v :: y₂)) :
    IsSourceSinkPath f (x₁ ++ a :: v :: y₂) := by
  refine ⟨by simp only [List.length_append, List.length_cons]; omega, ?_, ?_, ?_⟩
  · have h1 := List.isChain_append_cons_cons.mp hX.2.1
    have h2 := List.isChain_append_cons_cons.mp hY.2.1
    exact List.isChain_append_cons_cons.mpr ⟨h1.1, h2.2.1, h2.2.2⟩
  · intro s hs
    apply hX.2.2.1 s
    have : (x₁ ++ a :: v :: y₂).head? = (x₁ ++ a :: b :: x₂).head? := by cases x₁ <;> simp
    rwa [← this]
  · intro t ht
    apply hY.2.2.2 t
    have e1 : (x₁ ++ a :: v :: y₂).getLast? = (a :: v :: y₂).getLast? :=
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
    have e2 : (y₁ ++ a :: v :: y₂).getLast? = (a :: v :: y₂).getLast? :=
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
    rwa [e2, ← e1]

omit [Fintype V] in
private lemma ite_mem_eq_count {L : List (V × V)} (hL : L.Nodup) (e : V × V) :
    (if e ∈ L then (1 : ℝ) else 0) = (L.count e : ℝ) := by
  split_ifs with h
  · rw [List.count_eq_one_of_mem hL h]
    simp
  · rw [List.count_eq_zero_of_not_mem h]
    simp

private lemma edge_indicator_swap {f : V → V → ℝ} (hf : IsFlowGraph f) {x₁ x₂ y₁ y₂ : List V}
    {a b v : V} (hX : IsSourceSinkPath f (x₁ ++ a :: b :: x₂))
    (hY : IsSourceSinkPath f (y₁ ++ a :: v :: y₂)) (e : V × V) :
    (if e ∈ edges (x₁ ++ a :: v :: y₂) then (1 : ℝ) else 0) +
      (if e ∈ edges (y₁ ++ a :: b :: x₂) then 1 else 0) -
      (if e ∈ edges (x₁ ++ a :: b :: x₂) then 1 else 0) -
      (if e ∈ edges (y₁ ++ a :: v :: y₂) then 1 else 0) = 0 := by
  have hX' := isSourceSinkPath_splice hX hY
  have hY' := isSourceSinkPath_splice hY hX
  rw [ite_mem_eq_count (nodup_edges (nodup_of_isGraphPath hf hX'.2.1)),
    ite_mem_eq_count (nodup_edges (nodup_of_isGraphPath hf hY'.2.1)),
    ite_mem_eq_count (nodup_edges (nodup_of_isGraphPath hf hX.2.1)),
    ite_mem_eq_count (nodup_edges (nodup_of_isGraphPath hf hY.2.1)),
    edges_append_cons x₁ a (v :: y₂), edges_append_cons y₁ a (b :: x₂),
    edges_append_cons x₁ a (b :: x₂), edges_append_cons y₁ a (v :: y₂)]
  simp only [List.count_append]
  push_cast
  ring

omit [DecidableEq V] in
private lemma infix_of_reach {f : V → V → ℝ} (hf : IsFlowGraph f) {Q M L₁ L₂ : List V} {a : V}
    (hQ : IsGraphPath f (Q ++ [a])) (hM : M <+: Q ++ [a]) (hM0 : M ≠ [])
    (hL : IsGraphPath f (L₁ ++ a :: L₂)) (hML : M <:+: L₁ ++ a :: L₂) : M <:+: L₁ ++ [a] := by
  have hpL := pairwise_transGen_of_isChain hL
  have hpQ := pairwise_transGen_of_isChain hQ
  have hafter : ∀ z ∈ L₂, Relation.TransGen (IsEdge f) a z := by
    intro z hz
    rw [List.pairwise_append] at hpL
    exact List.rel_of_pairwise_cons hpL.2.1 hz
  have hbefore : ∀ z ∈ Q ++ [a], z = a ∨ Relation.TransGen (IsEdge f) z a := by
    intro z hz
    rw [List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | hz
    · rw [List.pairwise_append] at hpQ
      exact Or.inr (hpQ.2.2 z hz a (List.mem_singleton_self a))
    · exact Or.inl hz
  have hnot : ∀ z ∈ M, z ∉ L₂ := by
    intro z hz hz2
    rcases hbefore z (hM.subset hz) with rfl | h
    · exact hf.acyclic z (hafter z hz2)
    · exact hf.acyclic z (h.trans (hafter z hz2))
  obtain ⟨s, t, e⟩ := hML
  have e' : (s ++ M) ++ t = (L₁ ++ [a]) ++ L₂ := by simpa using e
  rcases List.append_eq_append_iff.mp e' with ⟨c, hc, -⟩ | ⟨c, hc, hL₂⟩
  · exact ⟨s, c, hc.symm⟩
  · rcases c.eq_nil_or_concat with rfl | ⟨c', z, rfl⟩
    · exact ⟨s, [], by simpa using hc⟩
    · exfalso
      obtain ⟨M', w, rfl⟩ := M.eq_nil_or_concat.resolve_left hM0
      simp only [List.concat_eq_append] at hc hL₂ hnot
      have hwz : w = z := by
        have hc2 : (s ++ M') ++ [w] = (L₁ ++ a :: c') ++ [z] := by simpa using hc
        simpa using (List.append_inj' hc2 rfl).2
      subst hwz
      exact hnot w (by simp) (by rw [hL₂]; simp)

omit [Fintype V] [DecidableEq V] in
private lemma take_eq_append {P : List V} {i : ℕ} (hi : i < P.length) :
    P.take (i + 1) = P.take i ++ [P[i]] := by
  rw [← List.take_concat_get hi, List.concat_eq_append]

private lemma swap_lt {f : V → V → ℝ} (hf : IsFlowGraph f) {T : Finset (List V)}
    (hT : ∀ q, IsSourceSinkPath f q → q ∈ T) {x : List V → ℝ} (hw : IsWeighting f T x)
    {P : List V} (hP : IsGraphPath f P) {i : ℕ} (hi2 : 2 ≤ i) (hi : i < P.length)
    {X Y : List V} (hX : X ∈ T) (hY : Y ∈ T) (hxX : 0 < x X) (hxY : 0 < x Y)
    (hXP : P.take (i + 1) <:+: X) (hYP : ¬ P.take i <:+: Y) {v : V}
    (hvb : v ≠ P[i]) (hYv : (P[i - 1], v) ∈ edges Y) :
    ∃ x', IsWeighting f T x' ∧ pot P T x' < pot P T x := by
  have hi1 : i - 1 < P.length := by omega
  have htake_i : P.take i = P.take (i - 1) ++ [P[i - 1]] := by
    rw [← take_eq_append hi1, show i - 1 + 1 = i by omega]
  have htake_succ : P.take (i + 1) = P.take (i - 1) ++ [P[i - 1], P[i]] := by
    rw [take_eq_append hi, htake_i, List.append_assoc, List.singleton_append]
  have hab_edge : (P[i - 1], P[i]) ∈ edges X := by
    apply mem_edges_of_infix hXP
    rw [htake_succ]
    exact mem_edges_iff.mpr ⟨P.take (i - 1), [], by simp⟩
  obtain ⟨x₁, x₂, rfl⟩ := mem_edges_iff.mp hab_edge
  obtain ⟨y₁, y₂, rfl⟩ := mem_edges_iff.mp hYv
  have hXs : IsSourceSinkPath f (x₁ ++ P[i - 1] :: P[i] :: x₂) := hw.2.1 _ hX
  have hYs : IsSourceSinkPath f (y₁ ++ P[i - 1] :: v :: y₂) := hw.2.1 _ hY
  have hX's := isSourceSinkPath_splice hXs hYs
  have hY's := isSourceSinkPath_splice hYs hXs
  have hX'T := hT _ hX's
  have hY'T := hT _ hY's
  have hXY : x₁ ++ P[i - 1] :: P[i] :: x₂ ≠ y₁ ++ P[i - 1] :: v :: y₂ := by
    intro h
    rw [← h] at hYP
    exact hYP ((List.take_prefix_take_left (by omega)).isInfix.trans hXP)
  obtain ⟨δ, hδX, hδY, hδ⟩ : ∃ δ, δ ≤ x (x₁ ++ P[i - 1] :: P[i] :: x₂) ∧
      δ ≤ x (y₁ ++ P[i - 1] :: v :: y₂) ∧ 0 < δ :=
    ⟨min _ _, min_le_left _ _, min_le_right _ _, lt_min hxX hxY⟩
  have hQpath : IsGraphPath f (P.take (i - 1) ++ [P[i - 1]]) := by
    rw [← htake_i]
    exact List.IsChain.infix hP (List.take_prefix i P).isInfix
  -- prefixes of `P` up to length `i` sit before the splice vertex in every path
  have hpre : ∀ j ≤ i, ∀ L₁ L₂ : List V,
      IsGraphPath f (L₁ ++ P[i - 1] :: L₂) → P.take j <:+: L₁ ++ P[i - 1] :: L₂ →
      P.take j <:+: L₁ ++ [P[i - 1]] := by
    intro j hj L₁ L₂ hL hML
    by_cases hM0 : P.take j = []
    · rw [hM0]
      exact List.nil_infix
    · refine infix_of_reach hf hQpath ?_ hM0 hL hML
      rw [← htake_i]
      exact List.take_prefix_take_left hj
  set X := x₁ ++ P[i - 1] :: P[i] :: x₂ with hX_def
  set Y := y₁ ++ P[i - 1] :: v :: y₂ with hY_def
  set X' := x₁ ++ P[i - 1] :: v :: y₂ with hX'_def
  set Y' := y₁ ++ P[i - 1] :: P[i] :: x₂ with hY'_def
  let x' : List V → ℝ := fun q => x q + δ * ((if q = X' then 1 else 0) +
    (if q = Y' then 1 else 0) - (if q = X then 1 else 0) - (if q = Y then 1 else 0))
  -- the change of every prefix weight
  let D : ℕ → ℝ := fun j => (if P.take j <:+: X' then 1 else 0) +
    (if P.take j <:+: Y' then 1 else 0) - (if P.take j <:+: X then 1 else 0) -
    (if P.take j <:+: Y then 1 else 0)
  have hwt : ∀ j, wt T x' (P.take j) = wt T x (P.take j) + δ * D j := fun j =>
    sum_ite_update x δ hX hY hX'T hY'T (fun q => P.take j <:+: q)
  have hD : ∀ j, D j ≤ 0 := by
    intro j
    by_cases hj : j ≤ i
    · have h1 : (if P.take j <:+: X' then (1 : ℝ) else 0) ≤ if P.take j <:+: X then 1 else 0 := by
        split_ifs with ha hb hb
        · exact le_rfl
        · exact absurd ((hpre j hj x₁ (v :: y₂) hX's.2.1 ha).trans
            (List.IsPrefix.isInfix ⟨P[i] :: x₂, by simp [hX_def]⟩)) hb
        · norm_num
        · exact le_rfl
      have h2 : (if P.take j <:+: Y' then (1 : ℝ) else 0) ≤ if P.take j <:+: Y then 1 else 0 := by
        split_ifs with ha hb hb
        · exact le_rfl
        · exact absurd ((hpre j hj y₁ (P[i] :: x₂) hY's.2.1 ha).trans
            (List.IsPrefix.isInfix ⟨v :: y₂, by simp [hY_def]⟩)) hb
        · norm_num
        · exact le_rfl
      simp only [D]
      linarith
    · have hpj : P.take (i + 1) <+: P.take j := List.take_prefix_take_left (by omega)
      have hnX' : ¬ P.take j <:+: X' := by
        intro h
        have hab : (P[i - 1], P[i]) ∈ edges X' := by
          apply mem_edges_of_infix (hpj.isInfix.trans h)
          rw [htake_succ]
          exact mem_edges_iff.mpr ⟨P.take (i - 1), [], by simp⟩
        have hav : (P[i - 1], v) ∈ edges X' := mem_edges_iff.mpr ⟨x₁, y₂, rfl⟩
        exact hvb (eq_of_mem_edges_of_nodup (nodup_of_isGraphPath hf hX's.2.1) hav hab)
      have hnY' : ¬ P.take j <:+: Y' := by
        intro h
        have hQ : P.take i <:+: Y' :=
          ((List.take_prefix_take_left (by omega : i ≤ i + 1)).isInfix.trans hpj.isInfix).trans h
        apply hYP
        refine (hpre i le_rfl y₁ (P[i] :: x₂) hY's.2.1 hQ).trans ?_
        exact List.IsPrefix.isInfix ⟨v :: y₂, by simp [hY_def]⟩
      have h3 : (0 : ℝ) ≤ if P.take j <:+: X then 1 else 0 := by split_ifs <;> norm_num
      have h4 : (0 : ℝ) ≤ if P.take j <:+: Y then 1 else 0 := by split_ifs <;> norm_num
      simp only [D, hnX', hnY', ite_false]
      linarith
  have hD1 : D (i + 1) ≤ -1 := by
    have hnX' : ¬ P.take (i + 1) <:+: X' := by
      intro h
      have hab : (P[i - 1], P[i]) ∈ edges X' := by
        apply mem_edges_of_infix h
        rw [htake_succ]
        exact mem_edges_iff.mpr ⟨P.take (i - 1), [], by simp⟩
      have hav : (P[i - 1], v) ∈ edges X' := mem_edges_iff.mpr ⟨x₁, y₂, rfl⟩
      exact hvb (eq_of_mem_edges_of_nodup (nodup_of_isGraphPath hf hX's.2.1) hav hab)
    have hnY' : ¬ P.take (i + 1) <:+: Y' := by
      intro h
      have hQ : P.take i <:+: Y' :=
        (List.take_prefix_take_left (by omega : i ≤ i + 1)).isInfix.trans h
      apply hYP
      refine (hpre i le_rfl y₁ (P[i] :: x₂) hY's.2.1 hQ).trans ?_
      exact List.IsPrefix.isInfix ⟨v :: y₂, by simp [hY_def]⟩
    have h4 : (0 : ℝ) ≤ if P.take (i + 1) <:+: Y then 1 else 0 := by split_ifs <;> norm_num
    simp only [D, hnX', hnY', hXP, ite_false, ite_true]
    linarith
  refine ⟨x', ⟨?_, hw.2.1, ?_⟩, ?_⟩
  · intro q hq
    have h0 := hw.1 q hq
    have hA : (0 : ℝ) ≤ (if q = X' then 1 else 0) + (if q = Y' then 1 else 0) := by
      split_ifs <;> norm_num
    have hB : δ * ((if q = X then (1 : ℝ) else 0) + (if q = Y then 1 else 0)) ≤ x q := by
      by_cases hqX : q = X
      · rw [hqX]
        simp only [hXY, ↓reduceIte, add_zero, mul_one]
        exact hδX
      · by_cases hqY : q = Y
        · rw [hqY]
          simp only [Ne.symm hXY, ↓reduceIte, zero_add, mul_one]
          exact hδY
        · simp only [hqX, hqY, ite_false, add_zero, mul_zero]
          exact h0
    simp only [x']
    nlinarith
  · intro u w
    have h := sum_ite_update x δ hX hY hX'T hY'T (fun q => (u, w) ∈ edges q)
    rw [hw.2.2 u w]
    simp only [x']
    rw [h, edge_indicator_swap hf hXs hYs (u, w)]
    ring
  · unfold pot
    apply sum_lt_sum
    · intro j _
      rw [hwt j]
      nlinarith [hD j]
    · exact ⟨i + 1, mem_range.mpr (by omega), by rw [hwt (i + 1)]; nlinarith [hD1]⟩

private lemma upper_step {f : V → V → ℝ} (hf : IsFlowGraph f) {T : Finset (List V)}
    (hT : ∀ q, IsSourceSinkPath f q → q ∈ T) {x : List V → ℝ} (hw : IsWeighting f T x)
    {P : List V} (hP : IsGraphPath f P)
    (hmin : ∀ x', IsWeighting f T x' → pot P T x ≤ pot P T x') {i : ℕ} (hi2 : 2 ≤ i)
    (hi : i < P.length) :
    wt T x (P.take (i + 1)) ≤
      max (wt T x (P.take i) - (outflow f P[i - 1] - f P[i - 1] P[i])) 0 := by
  have hi1 : i - 1 < P.length := by omega
  have htake_i : P.take i = P.take (i - 1) ++ [P[i - 1]] := by
    rw [← take_eq_append hi1, show i - 1 + 1 = i by omega]
  have htake_succ : P.take (i + 1) = P.take (i - 1) ++ [P[i - 1], P[i]] := by
    rw [take_eq_append hi, htake_i, List.append_assoc, List.singleton_append]
  by_contra hcon
  rw [not_le, max_lt_iff] at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨X, hX, hXP, hxX⟩ : ∃ X ∈ T, P.take (i + 1) <:+: X ∧ 0 < x X := by
    by_contra hne
    push Not at hne
    have : wt T x (P.take (i + 1)) ≤ 0 := sum_nonpos fun q hq => by
      split_ifs with h
      · exact hne q hq h
      · exact le_rfl
    linarith
  have hab_edge : ∀ q, P.take (i + 1) <:+: q → (P[i - 1], P[i]) ∈ edges q := by
    intro q hq
    apply mem_edges_of_infix hq
    rw [htake_succ]
    exact mem_edges_iff.mpr ⟨P.take (i - 1), [], by simp⟩
  have hexit_le : outflow f P[i - 1] - f P[i - 1] P[i] ≤
      ∑ q ∈ T, if (∃ v, v ≠ P[i] ∧ (P[i - 1], v) ∈ edges q) then x q else 0 := by
    rw [← sum_erase_snd f (P[i - 1], P[i])]
    simp only
    calc ∑ v ∈ univ.erase P[i], f P[i - 1] v
        = ∑ q ∈ T, ∑ v ∈ univ.erase P[i], (if (P[i - 1], v) ∈ edges q then x q else 0) := by
          rw [sum_comm]
          exact sum_congr rfl fun v _ => hw.2.2 _ v
      _ ≤ _ := by
          refine sum_le_sum fun q hq => ?_
          by_cases hE : ∃ v, v ≠ P[i] ∧ (P[i - 1], v) ∈ edges q
          · obtain ⟨v₀, hv₀b, hv₀⟩ := hE
            have hE' : ∃ v, v ≠ P[i] ∧ (P[i - 1], v) ∈ edges q := ⟨v₀, hv₀b, hv₀⟩
            simp only [hE', ↓reduceIte]
            rw [sum_eq_single v₀]
            · simp [hv₀]
            · intro v _ hvv₀
              have : (P[i - 1], v) ∉ edges q := fun h =>
                hvv₀ (eq_of_mem_edges_of_nodup (nodup_of_isGraphPath hf (hw.2.1 q hq).2.1) h hv₀)
              simp [this]
            · intro h
              exact absurd (mem_erase.mpr ⟨hv₀b, mem_univ v₀⟩) h
          · simp only [hE, ↓reduceIte]
            refine le_of_eq (sum_eq_zero fun v hv => ?_)
            have : (P[i - 1], v) ∉ edges q := fun h => hE ⟨v, (mem_erase.mp hv).1, h⟩
            simp [this]
  have hQexit : (∑ q ∈ T, if P.take i <:+: q ∧ ∃ v, v ≠ P[i] ∧ (P[i - 1], v) ∈ edges q
      then x q else 0) ≤ wt T x (P.take i) - wt T x (P.take (i + 1)) := by
    unfold wt
    rw [← sum_sub_distrib]
    refine sum_le_sum fun q hq => ?_
    have h0 := hw.1 q hq
    by_cases hc : P.take i <:+: q ∧ ∃ v, v ≠ P[i] ∧ (P[i - 1], v) ∈ edges q
    · obtain ⟨hQ, v, hvb, hv⟩ := hc
      have hn : ¬ P.take (i + 1) <:+: q := fun h =>
        hvb (eq_of_mem_edges_of_nodup (nodup_of_isGraphPath hf (hw.2.1 q hq).2.1) hv
          (hab_edge q h))
      have hE : ∃ v, v ≠ P[i] ∧ (P[i - 1], v) ∈ edges q := ⟨v, hvb, hv⟩
      simp [hQ, hn, hE]
    · simp only [hc, ↓reduceIte]
      by_cases hs : P.take (i + 1) <:+: q
      · have hQ : P.take i <:+: q :=
          (List.take_prefix_take_left (by omega : i ≤ i + 1)).isInfix.trans hs
        simp [hQ, hs]
      · by_cases hQ : P.take i <:+: q <;> simp [hQ, hs, h0]
  obtain ⟨Y, hY, hYP, hYexit, hxY⟩ : ∃ Y ∈ T, ¬ P.take i <:+: Y ∧
      (∃ v, v ≠ P[i] ∧ (P[i - 1], v) ∈ edges Y) ∧ 0 < x Y := by
    by_contra hne
    push Not at hne
    have : (∑ q ∈ T, if (∃ v, v ≠ P[i] ∧ (P[i - 1], v) ∈ edges q) then x q else 0) ≤
        ∑ q ∈ T, if P.take i <:+: q ∧ ∃ v, v ≠ P[i] ∧ (P[i - 1], v) ∈ edges q
          then x q else 0 := by
      refine sum_le_sum fun q hq => ?_
      by_cases hQ : P.take i <:+: q
      · by_cases hE : ∃ v, v ≠ P[i] ∧ (P[i - 1], v) ∈ edges q <;> simp [hQ, hE]
      · by_cases hE : ∃ v, v ≠ P[i] ∧ (P[i - 1], v) ∈ edges q
        · have := hne q hq hQ hE
          simp only [hE, hQ, false_and, ↓reduceIte]
          exact this
        · simp [hQ, hE]
    linarith
  obtain ⟨v, hvb, hYv⟩ := hYexit
  obtain ⟨x', hw', hlt⟩ := swap_lt hf hT hw hP hi2 hi hX hY hxX hxY hXP hYP hvb hYv
  linarith [hmin x' hw']

end Characterization

section Main

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A flow decomposition carrying little weight along a path.** Let `f` be a flow graph and let
`P` be a path of `f` with at least two vertices. Then some flow decomposition `D` of `f` has
`throughWeight D P ≤ max (excessFlow f P) 0`: the decomposition paths containing `P` carry total
weight at most the excess flow of `P`, or `0` when the excess flow is negative.

Source: Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu,
"Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372,
Section 3, Theorem 1 and its proof. -/
theorem exists_throughWeight_le {f : V → V → ℝ} (hf : IsFlowGraph f) {P : List V}
    (hP : IsGraphPath f P) (h2 : 2 ≤ P.length) :
    ∃ D : FlowDecomposition f, throughWeight D P ≤ max (excessFlow f P) 0 := by
  set T := allPaths f with hT_def
  have hT : ∀ q, IsSourceSinkPath f q → q ∈ T := fun q hq => (mem_allPaths hf).mpr hq
  have hT' : ∀ q ∈ T, IsSourceSinkPath f q := fun q hq => (mem_allPaths hf).mp hq
  let xOf : (T → ℝ) → List V → ℝ := fun y p => if h : p ∈ T then y ⟨p, h⟩ else 0
  have hxOf_mem : ∀ y (q : T), xOf y q.1 = y q := fun y q => by simp [xOf, q.2]
  let K : Set (T → ℝ) := {y | IsWeighting f T (xOf y)}
  have hcont : ∀ p, Continuous fun y : T → ℝ => xOf y p := by
    intro p
    by_cases h : p ∈ T
    · simp only [xOf, h, ↓reduceDIte]
      exact continuous_apply _
    · simp only [xOf, h, ↓reduceDIte]
      exact continuous_const
  have hcont_ite : ∀ (c : List V → Prop) [DecidablePred c],
      Continuous fun y : T → ℝ => ∑ q ∈ T, if c q then xOf y q else 0 := by
    intro c _
    refine continuous_finsetSum _ fun q _ => ?_
    by_cases hc : c q
    · simp only [hc, ↓reduceIte]
      exact hcont q
    · simp only [hc, ↓reduceIte]
      exact continuous_const
  have hclosed : IsClosed K := by
    have hK : K = (⋂ q ∈ T, {y | 0 ≤ xOf y q}) ∩
        ⋂ u, ⋂ v, {y | f u v = ∑ q ∈ T, if (u, v) ∈ edges q then xOf y q else 0} := by
      ext y
      simp only [K, IsWeighting, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hT', h.2⟩⟩
    rw [hK]
    exact IsClosed.inter (isClosed_biInter fun q _ => isClosed_le continuous_const (hcont q))
      (isClosed_iInter fun u => isClosed_iInter fun v =>
        isClosed_eq continuous_const (hcont_ite _))
  have hsub : K ⊆ Set.univ.pi fun _ => Set.Icc 0 (∑ a, ∑ b, f a b) := by
    intro y hy q _
    have hq := hT' q.1 q.2
    refine ⟨?_, ?_⟩
    · rw [← hxOf_mem y q]
      exact hy.1 q.1 q.2
    · obtain ⟨a, b, l, hql⟩ : ∃ a b l, q.1 = a :: b :: l := by
        match hm : q.1, hq.1 with
        | a :: b :: l, _ => exact ⟨a, b, l, rfl⟩
      have hab : (a, b) ∈ edges q.1 := by
        rw [hql]
        simp [edges]
      calc y q = xOf y q.1 := (hxOf_mem y q).symm
        _ = if (a, b) ∈ edges q.1 then xOf y q.1 else 0 := by simp [hab]
        _ ≤ ∑ p ∈ T, if (a, b) ∈ edges p then xOf y p else 0 :=
          single_le_sum (f := fun p => if (a, b) ∈ edges p then xOf y p else 0)
            (fun p hp => by
              split_ifs
              · exact hy.1 p hp
              · exact le_rfl) q.2
        _ = f a b := (hy.2.2 a b).symm
        _ ≤ ∑ b', f a b' := single_le_sum (f := fun b' => f a b')
            (fun b' _ => hf.nonneg a b') (mem_univ b)
        _ ≤ ∑ a', ∑ b', f a' b' := single_le_sum (f := fun a' => ∑ b', f a' b')
            (fun a' _ => sum_nonneg fun b' _ => hf.nonneg a' b') (mem_univ a)
  have hcompact : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  have hne : K.Nonempty := by
    obtain ⟨D⟩ := exists_flowDecomposition hf
    have hDT : D.paths ⊆ T := fun p hp => hT p (D.isSourceSinkPath p hp)
    let y0 : T → ℝ := fun q => if q.1 ∈ D.paths then D.weight q.1 else 0
    have hxy0 : ∀ p, xOf y0 p = if p ∈ D.paths then D.weight p else 0 := by
      intro p
      by_cases hp : p ∈ T
      · simp [xOf, y0, hp]
      · have : p ∉ D.paths := fun h => hp (hDT h)
        simp [xOf, hp, this]
    refine ⟨y0, ?_, hT', fun u v => ?_⟩
    · intro q _
      rw [hxy0]
      split_ifs with h
      · exact (D.weight_pos q h).le
      · exact le_rfl
    · rw [D.flow_eq u v, sum_filter, ← sum_subset hDT]
      · exact sum_congr rfl fun q hq => by rw [hxy0]; simp [hq]
      · intro q _ hq
        rw [hxy0]
        simp [hq]
  have hpot_cont : Continuous fun y : T → ℝ => pot P T (xOf y) :=
    continuous_finsetSum _ fun j _ => hcont_ite _
  obtain ⟨y, hyK, hymin⟩ := hcompact.exists_isMinOn hne hpot_cont.continuousOn
  set x := xOf y with hx_def
  have hw : IsWeighting f T x := hyK
  have hmin : ∀ x', IsWeighting f T x' → pot P T x ≤ pot P T x' := by
    intro x' hw'
    let z : T → ℝ := fun q => x' q.1
    have hxz : ∀ q ∈ T, xOf z q = x' q := fun q hq => by simp [xOf, z, hq]
    have hzK : z ∈ K := by
      refine ⟨fun q hq => by rw [hxz q hq]; exact hw'.1 q hq, hT', fun u v => ?_⟩
      rw [hw'.2.2 u v]
      exact sum_congr rfl fun q hq => by rw [hxz q hq]
    have h1 := isMinOn_iff.mp hymin z hzK
    have h2 : pot P T (xOf z) = pot P T x' := by
      unfold pot wt
      exact sum_congr rfl fun j _ => sum_congr rfl fun q hq => by rw [hxz q hq]
    rw [← h2]
    exact h1
  have hstep : ∀ i, 2 ≤ i → i ≤ P.length →
      wt T x (P.take i) ≤ max (excessFlow f (P.take i)) 0 := by
    intro i hi2 hile
    induction i, hi2 using Nat.le_induction with
    | base =>
      obtain ⟨u₁, u₂, rest, rfl⟩ : ∃ a b l, P = a :: b :: l := by
        match P, h2 with
        | a :: b :: l, _ => exact ⟨a, b, l, rfl⟩
      simp only [List.take_succ_cons, List.take_zero]
      rw [wt_pair hw]
      simp only [excessFlow, edges, List.map_nil, List.sum_nil, sub_zero]
      exact le_max_left _ _
    | succ i hi2 ih =>
      have hi : i < P.length := by omega
      have hi1 : i - 1 < P.length := by omega
      have h1 := upper_step hf hT hw hP hmin hi2 hi
      have h2' := ih (by omega)
      have htake_i : P.take i = P.take (i - 1) ++ [P[i - 1]] := by
        rw [← take_eq_append hi1, show i - 1 + 1 = i by omega]
      have hne0 : P.take (i - 1) ≠ [] := by
        apply List.ne_nil_of_length_pos
        rw [List.length_take]
        omega
      have hexc : excessFlow f (P.take (i + 1)) =
          excessFlow f (P.take i) - (outflow f P[i - 1] - f P[i - 1] P[i]) := by
        rw [take_eq_append hi, htake_i, List.append_assoc, List.singleton_append]
        exact excessFlow_append f hne0 _ _
      have hleak : 0 ≤ outflow f P[i - 1] - f P[i - 1] P[i] := by
        have := le_outflow hf P[i - 1] P[i]
        linarith
      rw [hexc]
      calc wt T x (P.take (i + 1))
          ≤ max (wt T x (P.take i) - (outflow f P[i - 1] - f P[i - 1] P[i])) 0 := h1
        _ ≤ max (max (excessFlow f (P.take i)) 0 - (outflow f P[i - 1] - f P[i - 1] P[i])) 0 :=
          max_le_max (by linarith) le_rfl
        _ = max (excessFlow f (P.take i) - (outflow f P[i - 1] - f P[i - 1] P[i])) 0 := by
          rcases le_total (excessFlow f (P.take i)) 0 with h | h
          · rw [max_eq_right h, max_eq_right (by linarith), max_eq_right (by linarith)]
          · rw [max_eq_left h]
  have hfin := hstep P.length h2 le_rfl
  rw [List.take_length] at hfin
  have hfilt : ∀ (c : List V → Prop) [DecidablePred c],
      (∑ p ∈ T.filter (fun q => 0 < x q) with c p, x p) = ∑ q ∈ T, if c q then x q else 0 := by
    intro c _
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun q hq => ?_
    have h0 := hw.1 q hq
    by_cases hpos : 0 < x q
    · simp [hpos]
    · have hq0 : x q = 0 := le_antisymm (not_lt.mp hpos) h0
      simp [hq0]
  refine ⟨⟨T.filter (fun q => 0 < x q), x, fun q hq => (mem_filter.mp hq).2,
    fun q hq => hT' q (mem_filter.mp hq).1, fun u v => by rw [hw.2.2 u v, hfilt]⟩, ?_⟩
  rw [throughWeight]
  dsimp only
  rw [hfilt]
  exact hfin

/-- **Excess-flow characterization of `w`-safe paths.** Let `f` be a flow graph, let `P` be a path
of `f` with at least two vertices and let `w > 0`. Then `P` is `w`-safe if and only if
`w ≤ excessFlow f P`.

Source: Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu,
"Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372,
Section 3, Theorem 1. -/
theorem isWSafe_iff {f : V → V → ℝ} (hf : IsFlowGraph f) {P : List V} (hP : IsGraphPath f P)
    (h2 : 2 ≤ P.length) {w : ℝ} (hw : 0 < w) : IsWSafe f w P ↔ w ≤ excessFlow f P := by
  constructor
  · intro hs
    obtain ⟨D, hD⟩ := exists_throughWeight_le hf hP h2
    have := hs D
    rcases le_total (excessFlow f P) 0 with h | h
    · rw [max_eq_right h] at hD
      linarith
    · rw [max_eq_left h] at hD
      linarith
  · intro h D
    exact h.trans (excessFlow_le_throughWeight hf hP h2 D)

/-- **Excess-flow characterization of safe paths.** Let `f` be a flow graph and let `P` be a path
of `f` with at least two vertices. Then `P` is safe if and only if `0 < excessFlow f P`.

Source: Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu,
"Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372,
Section 3, Theorem 1. -/
theorem isSafe_iff {f : V → V → ℝ} (hf : IsFlowGraph f) {P : List V} (hP : IsGraphPath f P)
    (h2 : 2 ≤ P.length) : IsSafe f P ↔ 0 < excessFlow f P := by
  constructor
  · rintro ⟨w, hw, hs⟩
    exact hw.trans_le ((isWSafe_iff hf hP h2 hw).mp hs)
  · intro h
    exact ⟨_, h, (isWSafe_iff hf hP h2 h).mpr le_rfl⟩

end Main

end Domains.Biology.Transcriptomics.FlowDecompositionSafety
