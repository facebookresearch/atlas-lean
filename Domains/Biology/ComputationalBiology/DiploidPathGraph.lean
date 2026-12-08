/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ReadAlignmentMatrix
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Range
import Mathlib.Tactic.Ring

/-!
# The diploid path graph of read bipartitions

For an alignment matrix `M` of `m` reads against `n` variant sites, Ebler, Haukness, Pesout,
Marschall and Paten (*Genome Biology* 20 (2019) 116, Methods, "A graphical representation of read
partitions") build a directed graph `G` whose vertices are a start and an end vertex, the
bipartitions of the active rows `A_j` of each column `j` (the set `𝓑_j`) and the bipartitions of
the active non-terminal rows `A'_j` of each column but the last (the set `𝓒_j`), and whose edges
join compatible bipartitions of consecutive layers. A start-to-end path, a diploid path, defines
the bipartition of the rows whose parts are the unions of the parts of its vertices, and Lemma 1
of the source says that this is a bijection onto the `2 ^ m` bipartitions of the rows. The graph
has at most `2 + (2n - 1) 2^maxCov` vertices and `2n 2^maxCov` edges, where `maxCov` is the
largest number of rows active at a column.

The vertices are encoded by layer: a vertex is a triple `(k, B¹, B²)` of a layer `k ≤ 2n` and a
bipartition `(B¹, B²)`. Layer `0` holds the start vertex `(0, ∅, ∅)`, layer `2j + 1` the members
of `𝓑_j`, layer `2j + 2` the members of `𝓒_j` for `j + 1 < n`, and layer `2n` the end vertex
`(2n, ∅, ∅)`, columns being numbered from `0`. A diploid path visits the layers `0, 1, …, 2n` in
turn, as the source's numbering `D_1 = start, D_2, …, D_{2n+1} = end` does. For `n = 0`, when
there are no rows either, the start and end vertices coincide, and the graph has one vertex and
no edge.

## Main results

* `Domains.Biology.ComputationalBiology.DiploidPathGraph.diploidPathGraph`: the graph, as its set
  of vertices and its set of edges.
* `Domains.Biology.ComputationalBiology.DiploidPathGraph.diploidPathGraph_spec`: diploid paths
  correspond bijectively to the `2 ^ m` bipartitions of the rows (Lemma 1 of the source), and the
  bounds on the numbers of vertices and edges.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.DiploidPathGraph

open Domains.Biology.ComputationalBiology.ReadAlignmentMatrix

variable {m n : ℕ} {α : Fin n → Type*} (M : AlignmentMatrix m n α)

/-- **Diploid path graph of read bipartitions** (Ebler, Haukness, Pesout, Marschall and Paten,
*Genome Biology* 20 (2019) 116, Methods). For an alignment matrix $M$ with $n$ columns, numbered
from $0$, let $\mathcal B_j$ be the set of bipartitions $(B^1, B^2)$ of the active rows $A_j$ of
column $j$ (`AlignmentMatrix.active`) and $\mathcal C_j$ that of the active non-terminal rows
$A'_j$ (`AlignmentMatrix.activeNonterminal`). The directed graph $G = (V_G, E_G)$ has the
vertices $\mathrm{start}$, $\mathrm{end}$, the members of every $\mathcal B_j$ and the members of
$\mathcal C_j$ for $j + 1 < n$ ($\mathcal C_{n-1}$ contributes no vertex), and an edge from each
vertex of a layer to each compatible (`BipartitionsCompatible`) vertex of the next layer, the
layers coming in the order
$\mathrm{start}, \mathcal B_0, \mathcal C_0, \mathcal B_1, \dots, \mathcal B_{n-1}, \mathrm{end}$:
the edges $\mathrm{start} \to B_0$, $B_j \to C_j$ and $C_j \to B_{j+1}$ between compatible
bipartitions, and $B_{n-1} \to \mathrm{end}$. A vertex is the triple $(k, B^1, B^2)$ of its layer
$k \le 2n$ and its bipartition: $\mathrm{start}$ is $(0, \emptyset, \emptyset)$, the members of
$\mathcal B_j$ are in layer $2j + 1$, those of $\mathcal C_j$ in layer $2j + 2$, and
$\mathrm{end}$ is $(2n, \emptyset, \emptyset)$. The value is the pair $(V_G, E_G)$ of the set of
vertices and the set of edges, an edge being an ordered pair of vertices. For $n = 0$ (and then
$m = 0$, as no row consists of gaps only), $\mathrm{start}$ and $\mathrm{end}$ are the same
vertex $(0, \emptyset, \emptyset)$, and $G$ has one vertex and no edge. -/
def diploidPathGraph :
    Finset (ℕ × Finset (Fin m) × Finset (Fin m)) ×
      Finset ((ℕ × Finset (Fin m) × Finset (Fin m)) × (ℕ × Finset (Fin m) × Finset (Fin m))) :=
  let rows : ℕ → Finset (Fin m) := fun k =>
    if k % 2 = 1 then M.active (k / 2)
    else if k = 0 ∨ k = 2 * n then ∅ else M.activeNonterminal (k / 2 - 1)
  let V := (Finset.range (2 * n + 1)).biUnion fun k =>
    (rows k).powerset.image fun P => (k, P, rows k \ P)
  (V, (V ×ˢ V).filter fun e => e.2.1 = e.1.1 + 1 ∧ BipartitionsCompatible e.1.2 e.2.2)

/-! ### Layers, vertices and edges -/

/-- The rows whose bipartitions make up layer `k`. -/
private def rows (k : ℕ) : Finset (Fin m) :=
  if k % 2 = 1 then M.active (k / 2)
  else if k = 0 ∨ k = 2 * n then ∅ else M.activeNonterminal (k / 2 - 1)

/-- The vertices of the diploid path graph. -/
private def vertices : Finset (ℕ × Finset (Fin m) × Finset (Fin m)) :=
  (Finset.range (2 * n + 1)).biUnion fun k =>
    (rows M k).powerset.image fun P => (k, P, rows M k \ P)

private lemma diploidPathGraph_eq : diploidPathGraph M =
    (vertices M, (vertices M ×ˢ vertices M).filter
      fun e => e.2.1 = e.1.1 + 1 ∧ BipartitionsCompatible e.1.2 e.2.2) := rfl

/-- Row `i` is in layer `k ≤ 2n` exactly when it has non-gap entries at columns `a` and `b` with
`2a + 1 ≤ k ≤ 2b + 1`. -/
private lemma mem_rows {k : ℕ} (hk : k ≤ 2 * n) {i : Fin m} :
    i ∈ rows M k ↔ ∃ a b : Fin n, (M.entry i a).isSome ∧ (M.entry i b).isSome ∧
      2 * (a : ℕ) + 1 ≤ k ∧ k ≤ 2 * (b : ℕ) + 1 := by
  unfold rows
  split_ifs with h1 h2
  · simp only [AlignmentMatrix.active, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, ha, hsa⟩, b, hb, hsb⟩
      exact ⟨a, b, hsa, hsb, by omega, by omega⟩
    · rintro ⟨a, b, hsa, hsb, ha, hb⟩
      exact ⟨⟨a, by omega, hsa⟩, b, by omega, hsb⟩
  · simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
    intro a b _ _ ha hb
    have := b.isLt
    omega
  · simp only [AlignmentMatrix.activeNonterminal, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, ha, hsa⟩, b, hb, hsb⟩
      exact ⟨a, b, hsa, hsb, by omega, by omega⟩
    · rintro ⟨a, b, hsa, hsb, ha, hb⟩
      exact ⟨⟨a, by omega, hsa⟩, b, by omega, hsb⟩

private lemma rows_zero : rows M 0 = ∅ := by simp [rows]

private lemma rows_two_mul : rows M (2 * n) = ∅ := by simp [rows]

/-- Every row is in some layer `k ≤ 2n`. -/
private lemma exists_mem_rows (i : Fin m) : ∃ k ≤ 2 * n, i ∈ rows M k := by
  obtain ⟨a, ha⟩ := M.exists_isSome_row i
  have := a.isLt
  exact ⟨2 * a + 1, by omega, (mem_rows M (by omega)).2 ⟨a, a, ha, ha, le_rfl, le_rfl⟩⟩

/-- The layers that hold a row form an interval. -/
private lemma mem_rows_of_le_of_le {k₁ k k₂ : ℕ} (hk₂ : k₂ ≤ 2 * n) (h₁ : k₁ ≤ k) (h₂ : k ≤ k₂)
    {i : Fin m} (hi₁ : i ∈ rows M k₁) (hi₂ : i ∈ rows M k₂) : i ∈ rows M k := by
  obtain ⟨a, -, ha, -, ha', -⟩ := (mem_rows M (h₁.trans (h₂.trans hk₂))).1 hi₁
  obtain ⟨-, b, -, hb, -, hb'⟩ := (mem_rows M hk₂).1 hi₂
  exact (mem_rows M (h₂.trans hk₂)).2 ⟨a, b, ha, hb, by omega, by omega⟩

/-- The number of rows active at a column is at most `maxCov`. -/
private lemma card_active_le (j : ℕ) :
    (M.active j).card ≤ Finset.univ.sup fun j : Fin n => (M.active j).card := by
  by_cases hj : j < n
  · exact Finset.le_sup (f := fun j : Fin n => (M.active j).card) (Finset.mem_univ ⟨j, hj⟩)
  · have : M.active j = ∅ := by
      ext i
      simp only [AlignmentMatrix.active, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and, not_exists]
      intro _ b hb
      have := b.isLt
      omega
    simp [this]

private lemma activeNonterminal_subset_active (j : ℕ) : M.activeNonterminal j ⊆ M.active j := by
  intro i
  simp only [AlignmentMatrix.activeNonterminal, AlignmentMatrix.active, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rintro ⟨ha, b, hb, hsb⟩
  exact ⟨ha, b, hb.le, hsb⟩

/-- Every layer holds at most `maxCov` rows. -/
private lemma card_rows_le (k : ℕ) :
    (rows M k).card ≤ Finset.univ.sup fun j : Fin n => (M.active j).card := by
  unfold rows
  split_ifs
  · exact card_active_le M _
  · simp
  · exact (Finset.card_le_card (activeNonterminal_subset_active M _)).trans (card_active_le M _)

/-- An odd layer holds every row of its two neighbouring layers. -/
private lemma rows_subset_of_odd {k : ℕ} (hk : k % 2 = 1) (hk' : k < 2 * n) {k' : ℕ}
    (hk'k : k' + 1 = k ∨ k' = k + 1) : rows M k' ⊆ rows M k := by
  intro i hi
  have hk'' : k' ≤ 2 * n := by omega
  obtain ⟨a, b, ha, hb, hak, hbk⟩ := (mem_rows M hk'').1 hi
  refine (mem_rows M hk'.le).2 ⟨a, b, ha, hb, ?_, ?_⟩
  · rcases hk'k with h | h
    · omega
    · -- `k' = k + 1` is even and positive, so `2a + 1 ≤ k'` gives `2a + 1 ≤ k`.
      omega
  · rcases hk'k with h | h <;> omega

private lemma mem_vertices {x : ℕ × Finset (Fin m) × Finset (Fin m)} :
    x ∈ vertices M ↔ x.1 ≤ 2 * n ∧ x.2.1 ⊆ rows M x.1 ∧ x.2.2 = rows M x.1 \ x.2.1 := by
  obtain ⟨k, P, Q⟩ := x
  simp only [vertices, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_powerset, Prod.mk.injEq]
  constructor
  · rintro ⟨k', hk', P', hP', rfl, rfl, rfl⟩
    exact ⟨by omega, hP', rfl⟩
  · rintro ⟨hk, hP, rfl⟩
    exact ⟨k, by omega, P, hP, rfl, rfl, rfl⟩

/-- Two bipartitions of sets `A` and `B` are compatible exactly when they agree on `A ∩ B`. -/
private lemma compatible_iff {ι : Type*} [DecidableEq ι] {A B X Y : Finset ι} (hX : X ⊆ A)
    (hY : Y ⊆ B) : BipartitionsCompatible (X, A \ X) (Y, B \ Y) ↔ X ∩ B = Y ∩ A := by
  simp only [BipartitionsCompatible, Finset.subset_iff, Finset.ext_iff, Finset.mem_inter,
    Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro ⟨h₁, h₂⟩ i
    constructor
    · rintro ⟨hiX, hiB⟩
      exact ⟨h₁ ⟨hiX, by tauto⟩, hX hiX⟩
    · rintro ⟨hiY, hiA⟩
      by_contra hiX
      have := h₂ ⟨⟨hiA, fun h => hiX ⟨h, hY hiY⟩⟩, Or.inl hiY⟩
      exact this.2 hiY
  · intro h
    refine ⟨fun i ⟨hiX, hi⟩ => ?_, fun i ⟨⟨hiA, hiX⟩, hi⟩ => ?_⟩
    · have hiB : i ∈ B := by rcases hi with hi | hi; exacts [hY hi, hi.1]
      exact ((h i).1 ⟨hiX, hiB⟩).1
    · have hiB : i ∈ B := by rcases hi with hi | hi; exacts [hY hi, hi.1]
      refine ⟨hiB, fun hiY => hiX ((h i).2 ⟨hiY, hiA⟩).1⟩

/-! ### Diploid paths -/

/-- The diploid path of the bipartition `(S, Sᶜ)`: its vertex in layer `k` puts the rows of
`S` in the first part. -/
private def pathOf (S : Finset (Fin m)) : List (ℕ × Finset (Fin m) × Finset (Fin m)) :=
  (List.range (2 * n + 1)).map fun k => (k, S ∩ rows M k, rows M k \ S)

private lemma mem_vertices_pathOf (S : Finset (Fin m)) {k : ℕ} (hk : k ≤ 2 * n) :
    (k, S ∩ rows M k, rows M k \ S) ∈ vertices M := by
  rw [mem_vertices]
  refine ⟨hk, Finset.inter_subset_right, ?_⟩
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  tauto

private lemma pathOf_isDiploid (S : Finset (Fin m)) :
    (pathOf M S).head? = some (0, ∅, ∅) ∧ (pathOf M S).getLast? = some (2 * n, ∅, ∅) ∧
      (pathOf M S).IsChain fun x y => (x, y) ∈ (diploidPathGraph M).2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [pathOf, List.head?_range, rows_zero]
  · simp [pathOf, List.getLast?_range, rows_two_mul]
  · rw [pathOf, List.isChain_map, List.isChain_range_succ]
    intro k hk
    rw [diploidPathGraph_eq]
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨mem_vertices_pathOf M S (by omega), mem_vertices_pathOf M S (by omega)⟩, by simp, ?_⟩
    have e₁ : rows M k \ S = rows M k \ (S ∩ rows M k) := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have e₂ : rows M (k + 1) \ S = rows M (k + 1) \ (S ∩ rows M (k + 1)) := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [e₁, e₂, compatible_iff Finset.inter_subset_right Finset.inter_subset_right]
    ext i
    simp only [Finset.mem_inter]
    tauto

private lemma bipartition_pathOf (S : Finset (Fin m)) :
    ((pathOf M S).toFinset.biUnion fun x => x.2.1) = S ∧
      ((pathOf M S).toFinset.biUnion fun x => x.2.2) = Finset.univ \ S := by
  constructor
  · ext i
    simp only [pathOf, Finset.mem_biUnion, List.mem_toFinset, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨_, ⟨k, -, rfl⟩, hi⟩
      exact (Finset.mem_inter.1 hi).1
    · intro hi
      obtain ⟨k, hk, hik⟩ := exists_mem_rows M i
      exact ⟨_, ⟨k, by omega, rfl⟩, Finset.mem_inter.2 ⟨hi, hik⟩⟩
  · ext i
    simp only [pathOf, Finset.mem_biUnion, List.mem_toFinset, List.mem_map, List.mem_range,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨k, -, rfl⟩, hi⟩
      exact (Finset.mem_sdiff.1 hi).2
    · intro hi
      obtain ⟨k, hk, hik⟩ := exists_mem_rows M i
      exact ⟨_, ⟨k, by omega, rfl⟩, Finset.mem_sdiff.2 ⟨hik, hi⟩⟩

/-- Every diploid path is the diploid path of its bipartition. -/
private lemma eq_pathOf {D : List (ℕ × Finset (Fin m) × Finset (Fin m))}
    (hhead : D.head? = some (0, ∅, ∅)) (hlast : D.getLast? = some (2 * n, ∅, ∅))
    (hchain : D.IsChain fun x y => (x, y) ∈ (diploidPathGraph M).2) :
    D = pathOf M (D.toFinset.biUnion fun x => x.2.1) := by
  rw [diploidPathGraph_eq] at hchain
  have hedge := List.isChain_iff_getElem.1 hchain
  simp only [Finset.mem_filter, Finset.mem_product] at hedge
  have hne : D ≠ [] := by rintro rfl; simp at hhead
  have h0 : D[0]'(List.length_pos_iff.2 hne) = (0, ∅, ∅) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (List.length_pos_iff.2 hne)] at hhead
    exact Option.some.inj hhead
  -- The vertex at position `k` is in layer `k`.
  have hlayer : ∀ k (hk : k < D.length), (D[k]'hk).1 = k := by
    intro k
    induction k with
    | zero => intro hk; rw [h0]
    | succ k ih =>
      intro hk
      rw [(hedge k hk).2.1, ih (by omega)]
  have hlen : D.length = 2 * n + 1 := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by
      have := List.length_pos_iff.2 hne; omega)] at hlast
    have := congrArg Prod.fst (Option.some.inj hlast)
    rw [hlayer _ (by have := List.length_pos_iff.2 hne; omega)] at this
    have := List.length_pos_iff.2 hne
    omega
  -- Every vertex of the path is a vertex of the graph.
  have hvert : ∀ k (hk : k < D.length), D[k]'hk ∈ vertices M := by
    intro k hk
    by_cases hk' : k + 1 < D.length
    · exact (hedge k hk').1.1
    · have hlast' := hlast
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast'
      have : k = D.length - 1 := by omega
      subst this
      rw [Option.some.inj hlast', mem_vertices]
      simp [rows_two_mul]
  have hfst : ∀ k (hk : k < D.length), (D[k]'hk).2.1 ⊆ rows M k := by
    intro k hk
    have := ((mem_vertices M).1 (hvert k hk)).2.1
    rwa [hlayer k hk] at this
  have hsnd : ∀ k (hk : k < D.length), (D[k]'hk).2.2 = rows M k \ (D[k]'hk).2.1 := by
    intro k hk
    have := ((mem_vertices M).1 (hvert k hk)).2.2
    rwa [hlayer k hk] at this
  -- Consecutive vertices agree on their common rows.
  have hagree : ∀ k (hk : k + 1 < D.length),
      (D[k]'(by omega)).2.1 ∩ rows M (k + 1) = (D[k + 1]'hk).2.1 ∩ rows M k := by
    intro k hk
    have hc := (hedge k hk).2.2
    have e₁ : D[k]'(by omega) = (k, (D[k]'(by omega)).2.1, rows M k \ (D[k]'(by omega)).2.1) := by
      ext
      · exact hlayer k (by omega)
      · rfl
      · rw [hsnd k (by omega)]
    have e₂ : D[k + 1]'hk =
        (k + 1, (D[k + 1]'hk).2.1, rows M (k + 1) \ (D[k + 1]'hk).2.1) := by
      ext
      · exact hlayer (k + 1) hk
      · rfl
      · rw [hsnd (k + 1) hk]
    rw [e₁, e₂] at hc
    exact (compatible_iff (hfst k (by omega)) (hfst (k + 1) hk)).1 hc
  -- A row in every layer from `k₁` to `k₂` is on the same side at both.
  have hprop : ∀ (i : Fin m) (k₁ d : ℕ) (hd : k₁ + d < D.length),
      (∀ t, k₁ ≤ t → t ≤ k₁ + d → i ∈ rows M t) →
        (i ∈ (D[k₁]'(by omega)).2.1 ↔ i ∈ (D[k₁ + d]'hd).2.1) := by
    intro i k₁ d
    induction d with
    | zero => intro _ _; rfl
    | succ d ih =>
      intro hd hrows
      rw [ih (by omega) (fun t h₁ h₂ => hrows t h₁ (by omega))]
      have h := hagree (k₁ + d) (by omega)
      have hi₁ := hrows (k₁ + d) (by omega) (by omega)
      have hi₂ := hrows (k₁ + d + 1) (by omega) (by omega)
      constructor
      · intro hi
        have : i ∈ (D[k₁ + d]'(by omega)).2.1 ∩ rows M (k₁ + d + 1) := Finset.mem_inter.2 ⟨hi, hi₂⟩
        rw [h] at this
        exact (Finset.mem_inter.1 this).1
      · intro hi
        have : i ∈ (D[k₁ + d + 1]'hd).2.1 ∩ rows M (k₁ + d) := Finset.mem_inter.2 ⟨hi, hi₁⟩
        rw [← h] at this
        exact (Finset.mem_inter.1 this).1
  set S := D.toFinset.biUnion fun x => x.2.1 with hS
  have hpart : ∀ k (hk : k < D.length), (D[k]'hk).2.1 = S ∩ rows M k := by
    intro k hk
    ext i
    constructor
    · intro hi
      refine Finset.mem_inter.2 ⟨?_, hfst k hk hi⟩
      exact Finset.mem_biUnion.2 ⟨_, List.mem_toFinset.2 (List.getElem_mem hk), hi⟩
    · rintro hi
      obtain ⟨hiS, hik⟩ := Finset.mem_inter.1 hi
      obtain ⟨x, hx, hix⟩ := Finset.mem_biUnion.1 hiS
      obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hx)
      have hik' : i ∈ rows M k' := hfst k' hk' hix
      rcases le_total k k' with hkk | hkk
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk
        exact (hprop i k d hk' fun t h₁ h₂ =>
          mem_rows_of_le_of_le M (by omega) h₁ h₂ hik hik').2 hix
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk
        exact (hprop i k' d hk fun t h₁ h₂ =>
          mem_rows_of_le_of_le M (by omega) h₁ h₂ hik' hik).1 hix
  apply List.ext_getElem
  · simp [pathOf, hlen]
  · intro k hk hk'
    simp only [pathOf, List.getElem_map, List.getElem_range]
    refine Prod.ext (hlayer k hk) (Prod.ext (hpart k hk) ?_)
    change (D[k]'hk).2.2 = rows M k \ S
    rw [hsnd k hk, hpart k hk]
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto

/-! ### Counting -/

private lemma card_vertices_le :
    (vertices M).card ≤
      2 + (2 * n - 1) * 2 ^ (Finset.univ.sup fun j : Fin n => (M.active j).card) := by
  set c := Finset.univ.sup fun j : Fin n => (M.active j).card
  have hterm : ∀ k, ((rows M k).powerset.image fun P => (k, P, rows M k \ P)).card ≤
      2 ^ (rows M k).card := fun k => (Finset.card_image_le).trans (Finset.card_powerset _).le
  calc (vertices M).card
      ≤ ∑ k ∈ Finset.range (2 * n + 1), 2 ^ (rows M k).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => hterm k)
    _ ≤ 2 + (2 * n - 1) * 2 ^ c := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [rows_zero]
      obtain ⟨p, hp⟩ : ∃ p, 2 * n = p + 1 := ⟨2 * n - 1, by omega⟩
      rw [hp, Finset.sum_range_succ, Finset.sum_range_succ', ← hp, rows_two_mul, rows_zero]
      have hsum : ∑ k ∈ Finset.range p, 2 ^ (rows M (k + 1)).card ≤ p * 2 ^ c := by
        have := Finset.sum_le_card_nsmul (Finset.range p) (fun k => 2 ^ (rows M (k + 1)).card)
          (2 ^ c) fun k _ => Nat.pow_le_pow_right (by norm_num) (card_rows_le M _)
        simpa using this
      have : p = 2 * n - 1 := by omega
      subst this
      simp only [Finset.card_empty, pow_zero]
      omega

private lemma card_edges_le :
    ((vertices M ×ˢ vertices M).filter
      fun e => e.2.1 = e.1.1 + 1 ∧ BipartitionsCompatible e.1.2 e.2.2).card ≤
      2 * n * 2 ^ (Finset.univ.sup fun j : Fin n => (M.active j).card) := by
  set c := Finset.univ.sup fun j : Fin n => (M.active j).card
  set E := (vertices M ×ˢ vertices M).filter
      fun e => e.2.1 = e.1.1 + 1 ∧ BipartitionsCompatible e.1.2 e.2.2
  -- The vertices of the odd layers, the members of the sets `𝓑_j`.
  set B := (Finset.range n).biUnion fun j =>
    (M.active j).powerset.image fun P => (2 * j + 1, P, M.active j \ P)
  have hB : B.card ≤ n * 2 ^ c := by
    calc B.card ≤ ∑ j ∈ Finset.range n, 2 ^ (M.active j).card :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ =>
            (Finset.card_image_le).trans (Finset.card_powerset _).le)
      _ ≤ n * 2 ^ c := by
          have := Finset.sum_le_card_nsmul (Finset.range n) (fun j => 2 ^ (M.active j).card)
            (2 ^ c) fun j _ => Nat.pow_le_pow_right (by norm_num) (card_active_le M j)
          simpa using this
  have hmemB : ∀ x ∈ vertices M, x.1 % 2 = 1 → x ∈ B := by
    intro x hx hodd
    obtain ⟨hk, hP, hQ⟩ := (mem_vertices M).1 hx
    have hrows : rows M x.1 = M.active (x.1 / 2) := by simp [rows, hodd]
    simp only [B, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_powerset]
    refine ⟨x.1 / 2, by omega, x.2.1, hrows ▸ hP, ?_⟩
    obtain ⟨k, P, Q⟩ := x
    simp only at hk hP hQ hrows hodd ⊢
    rw [hQ, hrows]
    congr 1
    omega
  -- Each edge has exactly one end in an odd layer; send it to that end and its direction.
  let f : (ℕ × Finset (Fin m) × Finset (Fin m)) × (ℕ × Finset (Fin m) × Finset (Fin m)) →
      (ℕ × Finset (Fin m) × Finset (Fin m)) × Bool :=
    fun e => if e.1.1 % 2 = 1 then (e.1, true) else (e.2, false)
  have hf : ∀ e ∈ E, f e ∈ B ×ˢ (Finset.univ : Finset Bool) := by
    intro e he
    simp only [E, Finset.mem_filter, Finset.mem_product] at he
    obtain ⟨⟨h₁, h₂⟩, hl, -⟩ := he
    simp only [f]
    split_ifs with h
    · exact Finset.mem_product.2 ⟨hmemB _ h₁ h, Finset.mem_univ _⟩
    · exact Finset.mem_product.2 ⟨hmemB e.2 h₂ (by omega), Finset.mem_univ _⟩
  -- The part of a vertex of a neighbouring layer is determined by the odd-layer vertex.
  have hdet : ∀ x ∈ vertices M, ∀ y ∈ vertices M, x.1 % 2 = 1 → (y.1 + 1 = x.1 ∨ y.1 = x.1 + 1) →
      (BipartitionsCompatible x.2 y.2 ∨ BipartitionsCompatible y.2 x.2) →
      y.2.1 = x.2.1 ∩ rows M y.1 := by
    intro x hx y hy hodd hxy hc
    obtain ⟨hxk, hxP, hxQ⟩ := (mem_vertices M).1 hx
    obtain ⟨hyk, hyP, hyQ⟩ := (mem_vertices M).1 hy
    have hsub : rows M y.1 ⊆ rows M x.1 := rows_subset_of_odd M hodd (by omega) hxy
    have hagree : x.2.1 ∩ rows M y.1 = y.2.1 ∩ rows M x.1 := by
      obtain ⟨k, P, Q⟩ := x
      obtain ⟨l, P', Q'⟩ := y
      simp only at hxQ hyQ hxP hyP ⊢
      subst hxQ hyQ
      rcases hc with hc | hc
      · exact (compatible_iff hxP hyP).1 hc
      · exact ((compatible_iff hyP hxP).1 hc).symm
    rw [hagree, Finset.inter_eq_left.2 (hyP.trans hsub)]
  have hinj : Set.InjOn f E := by
    intro e he e' he' hee'
    simp only [E, Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at he he'
    obtain ⟨⟨h₁, h₂⟩, hl, hc⟩ := he
    obtain ⟨⟨h₁', h₂'⟩, hl', hc'⟩ := he'
    simp only [f] at hee'
    obtain ⟨⟨k, P, Q⟩, ⟨l, R, T⟩⟩ := e
    obtain ⟨⟨k', P', Q'⟩, ⟨l', R', T'⟩⟩ := e'
    simp only at hl hl' hc hc' hee' h₁ h₂ h₁' h₂'
    split_ifs at hee' with ha hb hb
    · -- Both edges leave the same odd-layer vertex.
      simp only [Prod.mk.injEq, and_true] at hee'
      obtain ⟨rfl, rfl, rfl⟩ := hee'
      have e₁ := hdet _ h₁ _ h₂ ha (Or.inr hl) (Or.inl hc)
      have e₂ := hdet _ h₁ _ h₂' ha (Or.inr hl') (Or.inl hc')
      simp only at e₁ e₂
      have hR : R = R' := by rw [e₁, e₂, hl, hl']
      have hT : T = T' := by
        have hT₁ : T = rows M l \ R := ((mem_vertices M).1 h₂).2.2
        have hT₂ : T' = rows M l' \ R' := ((mem_vertices M).1 h₂').2.2
        rw [hT₁, hT₂, hl, hl', hR]
      simp [hl, hl', hR, hT]
    · simp at hee'
    · simp at hee'
    · -- Both edges enter the same odd-layer vertex.
      simp only [Prod.mk.injEq, and_true] at hee'
      obtain ⟨rfl, rfl, rfl⟩ := hee'
      have hodd : l % 2 = 1 := by omega
      have e₁ := hdet _ h₂ _ h₁ hodd (Or.inl hl.symm) (Or.inr hc)
      have e₂ := hdet _ h₂ _ h₁' hodd (Or.inl hl'.symm) (Or.inr hc')
      simp only at e₁ e₂
      have hk : k = k' := by omega
      subst hk
      have hP : P = P' := by rw [e₁, e₂]
      have hQ : Q = Q' := by
        have hQ₁ : Q = rows M k \ P := ((mem_vertices M).1 h₁).2.2
        have hQ₂ : Q' = rows M k \ P' := ((mem_vertices M).1 h₁').2.2
        rw [hQ₁, hQ₂, hP]
      simp [hP, hQ]
  calc E.card ≤ (B ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_le_card_of_injOn f hf hinj
    _ = 2 * B.card := by rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
    _ ≤ 2 * n * 2 ^ c := by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hB

/-- **Diploid paths and the size of the diploid path graph** (Ebler, Haukness, Pesout, Marschall
and Paten, *Genome Biology* 20 (2019) 116, Methods, Lemma 1 and the bounds stated before it). Let
$G = (V_G, E_G)$ be the diploid path graph of an alignment matrix $M$ with $m$ rows and $n$
columns (`diploidPathGraph`).

1. A diploid path is a start-to-end path $D$ of $G$: a list of vertices from
$\mathrm{start} = (0, \emptyset, \emptyset)$ to $\mathrm{end} = (2n, \emptyset, \emptyset)$ in
which each vertex is joined to the next by an edge. Its bipartition is
$B_D = (B_D^1, B_D^2)$, where $B_D^1$ and $B_D^2$ are the unions of the first and of the second
parts of its vertices. The map $D \mapsto B_D$ is a bijection from the diploid paths onto the
bipartitions $(B^1, B^2)$ of the rows of $M$, the pairs of disjoint sets of rows with
$B^1 \cup B^2$ the set of all rows.
2. There are $2^m$ bipartitions of the rows of $M$.
3. With $\mathrm{maxCov} = \max_j |A_j|$ the largest number of rows active at a column, $G$ has
at most $2 + (2n - 1)\,2^{\mathrm{maxCov}}$ vertices and at most $2n\,2^{\mathrm{maxCov}}$
edges, the subtraction $2n - 1$ being that of `ℕ`, so that for $n = 0$ the vertex bound reads
$2$. (That $G$ then has one vertex, as $\mathrm{start} = \mathrm{end}$, and no edge follows from
the definition of `diploidPathGraph` and is not part of this theorem.)
-/
theorem diploidPathGraph_spec :
    Set.BijOn (fun D : List (ℕ × Finset (Fin m) × Finset (Fin m)) =>
        (D.toFinset.biUnion fun x => x.2.1, D.toFinset.biUnion fun x => x.2.2))
      {D | D.head? = some (0, ∅, ∅) ∧ D.getLast? = some (2 * n, ∅, ∅) ∧
        D.IsChain fun x y => (x, y) ∈ (diploidPathGraph M).2}
      {B | B.1 ∪ B.2 = Finset.univ ∧ Disjoint B.1 B.2} ∧
    {B : Finset (Fin m) × Finset (Fin m) | B.1 ∪ B.2 = Finset.univ ∧ Disjoint B.1 B.2}.ncard =
      2 ^ m ∧
    (diploidPathGraph M).1.card ≤
      2 + (2 * n - 1) * 2 ^ (Finset.univ.sup fun j : Fin n => (M.active j).card) ∧
    (diploidPathGraph M).2.card ≤
      2 * n * 2 ^ (Finset.univ.sup fun j : Fin n => (M.active j).card) := by
  have hbip : ∀ S : Finset (Fin m), S ∪ (Finset.univ \ S) = Finset.univ ∧
      Disjoint S (Finset.univ \ S) :=
    fun S => ⟨Finset.union_sdiff_of_subset (Finset.subset_univ S), Finset.disjoint_sdiff⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro D ⟨hhead, hlast, hchain⟩
    obtain ⟨-, h₂⟩ := bipartition_pathOf M (D.toFinset.biUnion fun x => x.2.1)
    rw [← eq_pathOf M hhead hlast hchain] at h₂
    have := hbip (D.toFinset.biUnion fun x => x.2.1)
    rw [← h₂] at this
    exact this
  · rintro D ⟨hhead, hlast, hchain⟩ D' ⟨hhead', hlast', hchain'⟩ h
    rw [eq_pathOf M hhead hlast hchain, eq_pathOf M hhead' hlast' hchain']
    exact congrArg (pathOf M) (Prod.mk.inj h).1
  · rintro ⟨B₁, B₂⟩ ⟨hunion, hdisj⟩
    refine ⟨pathOf M B₁, pathOf_isDiploid M B₁, ?_⟩
    simp only [(bipartition_pathOf M B₁).1, (bipartition_pathOf M B₁).2, Prod.mk.injEq, true_and]
    rw [← hunion, Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hdisj.symm]
  · have : {B : Finset (Fin m) × Finset (Fin m) | B.1 ∪ B.2 = Finset.univ ∧ Disjoint B.1 B.2} =
        ↑((Finset.univ : Finset (Finset (Fin m))).image fun S => (S, Finset.univ \ S)) := by
      ext ⟨B₁, B₂⟩
      simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨hunion, hdisj⟩
        refine ⟨B₁, rfl, ?_⟩
        rw [← hunion, Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hdisj.symm]
      · rintro ⟨S, rfl, rfl⟩
        exact hbip S
    rw [this, Set.ncard_coe_finset,
      Finset.card_image_of_injective _ (fun S T h => (Prod.mk.inj h).1), Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin]
  · rw [diploidPathGraph_eq]
    exact card_vertices_le M
  · rw [diploidPathGraph_eq]
    exact card_edges_le M

end Domains.Biology.ComputationalBiology.DiploidPathGraph
