/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph
public import MathlibExt.Combinatorics.SimpleGraph.ListColoring

/-!
# List chromatic index of a loopless multigraph

For an edge-indexed multigraph with finitely many edges, the line graph is
`Nat.card E`-list-colorable: every vertex has fewer than `Nat.card E` neighbors, so a greedy
coloring from lists of that many colors always succeeds. Hence a least such number exists;
it is the list chromatic index, and it is zero when the edge type is empty.

The main result is `MathlibExt.GraphTheory.ListChromaticIndexWanted.exists_listChromaticIndex`,
proved via a greedy list-coloring helper for simple graphs (a private helper): the helper is
proved by induction on the finite set of vertices colored so far, and is applied to the line
graph with all edges. Then `Nat.find` gives leastness.

The finite-edge bound and the empty-edge value are proved here.

Sources:
- Fred Galvin, *The List Chromatic Index of a Bipartite Multigraph*,
  [abstract, p. 153](https://www.sciencedirect.com/science/article/pii/S0095895685710118),
  defines the list chromatic index for multigraphs using a prescribed list at each edge.
- Reinhard Diestel, *Graph Theory*, 6th ed.,
  [§5.4, p. 134](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=12),
  defines the list index via the line graph for simple graphs.
- O. V. Borodin, A. V. Kostochka and D. R. Woodall, "List edge and list total colourings
  of multigraphs", Journal of Combinatorial Theory, Series B 71(2):184–204 (1997), Section 1,
  p. 185, doi:10.1006/jctb.1997.1780.
- J. McDonald, "On Galvin orientations of line graphs and list-edge-colouring",
  arXiv:1508.01820v1 (2015), Section 1, p. 1.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.ListChromaticIndexWanted

/-- **Greedy list coloring.** Let `G` be a simple graph and `C` a nonempty type of colors.
Let `T` be a finite set of vertices and `f` assign a finite set of colors to each vertex, such
that every vertex of `T` has fewer neighbors in `T` than colors in `f v`. Then there is a
coloring from these lists that is proper on `T`: color one vertex at a time, always picking a
list color not used on its neighbors. -/
private theorem exists_coloring_of_forall_lt {V C : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] [Nonempty C]
    (T : Finset V) :
    ∀ (f : V → Finset C),
    (∀ v ∈ T, (T.filter (G.Adj v ·)).card < (f v).card) →
    ∃ c : V → C, (∀ v ∈ T, c v ∈ f v) ∧
      ∀ v ∈ T, ∀ w ∈ T, G.Adj v w → c v ≠ c w := by
  classical
  induction T using Finset.induction with
  | empty =>
      intro f _
      obtain ⟨x₀⟩ := (inferInstance : Nonempty C)
      exact ⟨fun _ => x₀, fun v hv => absurd hv (Finset.notMem_empty v),
        fun v hv => absurd hv (Finset.notMem_empty v)⟩
  | insert a S ha ih =>
      intro f hf
      have hfS : ∀ v ∈ S, (S.filter (G.Adj v ·)).card < (f v).card := by
        intro v hv
        have hsub : S.filter (G.Adj v ·) ⊆ (insert a S).filter (G.Adj v ·) := by
          intro w hw
          rw [Finset.mem_filter] at hw ⊢
          exact ⟨Finset.mem_insert_of_mem hw.1, hw.2⟩
        exact lt_of_le_of_lt (Finset.card_le_card hsub) (hf v (Finset.mem_insert_of_mem hv))
      obtain ⟨c, hc_mem, hc_proper⟩ := ih f hfS
      have hfilter : (insert a S).filter (G.Adj a ·) = S.filter (G.Adj a ·) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hw, hadj⟩
          · exact absurd hadj G.irrefl
          · exact ⟨hw, hadj⟩
        · rintro ⟨hw, hadj⟩
          exact ⟨Or.inr hw, hadj⟩
      have hlt : (S.filter (G.Adj a ·)).card < (f a).card := by
        have h := hf a (Finset.mem_insert_self a S)
        rwa [hfilter] at h
      have himg : ((S.filter (G.Adj a ·)).image c).card ≤ (S.filter (G.Adj a ·)).card :=
        Finset.card_image_le
      have hpos : (f a \ (S.filter (G.Adj a ·)).image c).Nonempty :=
        Finset.sdiff_nonempty_of_card_lt_card (lt_of_le_of_lt himg hlt)
      obtain ⟨x, hx⟩ := hpos
      rw [Finset.mem_sdiff] at hx
      have hup_self : Function.update c a x a = x := Function.update_self a x c
      have hup_ne : ∀ {v : V}, v ≠ a → Function.update c a x v = c v :=
        fun h => Function.update_of_ne h x c
      refine ⟨Function.update c a x, ?_, ?_⟩
      · intro v hv
        rw [Finset.mem_insert] at hv
        rcases hv with hva | hvS
        · subst v
          rw [hup_self]
          exact hx.1
        · have hne : v ≠ a := by
            rintro rfl
            exact ha hvS
          rw [hup_ne hne]
          exact hc_mem v hvS
      · intro v hv w hw hadj
        rw [Finset.mem_insert] at hv hw
        rcases hv with hva | hvS <;> rcases hw with hwa | hwS
        · subst v
          subst w
          exact absurd hadj G.irrefl
        · subst v
          have hwa' : w ≠ a := by
            rintro rfl
            exact ha hwS
          rw [hup_self, hup_ne hwa']
          intro hcon
          exact hx.2 (Finset.mem_image.mpr
            ⟨w, Finset.mem_filter.mpr ⟨hwS, hadj⟩, hcon.symm⟩)
        · subst w
          have hva' : v ≠ a := by
            rintro rfl
            exact ha hvS
          rw [hup_ne hva', hup_self]
          intro hcon
          exact hx.2 (Finset.mem_image.mpr
            ⟨v, Finset.mem_filter.mpr ⟨hvS, hadj.symm⟩, hcon⟩)
        · have hva' : v ≠ a := by
            rintro rfl
            exact ha hvS
          have hwa' : w ≠ a := by
            rintro rfl
            exact ha hwS
          rw [hup_ne hva', hup_ne hwa']
          exact hc_proper v hvS w hwS hadj

/-- **List chromatic index of a loopless multigraph.** For an edge-indexed multigraph with
finitely many edges, the list chromatic index is the least natural number `k` for which its
line graph is `k`-list-colorable. Such a number exists: lists of at least `Nat.card E` colours
suffice. The index is zero when the edge type is empty.

`IsChoiceNumber` specifies this leastness using `IsListColorable`: every assignment of finite
lists of at least `k` colours admits a proper colouring from those lists. Vertices of the line
graph are edge identities, so distinct edges sharing an endpoint, including parallel edges,
receive distinct colours. Looplessness is part of `EdgeIndexedMultigraph`; the vertex type
need not be finite.

Existence, the finite-edge bound and the empty-edge value are proved here.

Sources:
- Fred Galvin, *The List Chromatic Index of a Bipartite Multigraph*,
  [abstract, p. 153](https://www.sciencedirect.com/science/article/pii/S0095895685710118),
  defines the list chromatic index for multigraphs using a prescribed list at each edge.
- Reinhard Diestel, *Graph Theory*, 6th ed.,
  [§5.4, p. 134](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=12),
  defines the list index via the line graph for simple graphs.
- O. V. Borodin, A. V. Kostochka and D. R. Woodall, "List edge and list total colourings
  of multigraphs", Journal of Combinatorial Theory, Series B 71(2):184–204 (1997), Section 1,
  p. 185, doi:10.1006/jctb.1997.1780.
- J. McDonald, "On Galvin orientations of line graphs and list-edge-colouring",
  arXiv:1508.01820v1 (2015), Section 1, p. 1. -/
public theorem exists_listChromaticIndex {V E : Type*} [Finite E]
    (M : SimpleGraph.EdgeIndexedMultigraph V E) :
    M.lineGraph.IsListColorable (Nat.card E) ∧
      ∃ k : ℕ, M.lineGraph.IsChoiceNumber k ∧ (IsEmpty E → k = 0) := by
  classical
  have hfin : Fintype E := Fintype.ofFinite E
  have hcolor : M.lineGraph.IsListColorable (Nat.card E) := by
    intro C _ lists hlists
    by_cases hE : Nonempty E
    · have hcard : 0 < Nat.card E := Nat.card_pos
      obtain ⟨e₀⟩ := hE
      have hC : Nonempty C := by
        have hne : (lists e₀).Nonempty :=
          Finset.card_pos.mp (lt_of_lt_of_le hcard (hlists e₀))
        obtain ⟨x, _⟩ := hne
        exact ⟨x⟩
      have hbound : ∀ v ∈ (Finset.univ : Finset E),
          (Finset.univ.filter (M.lineGraph.Adj v ·)).card < (lists v).card := by
        intro v _
        have hmem : v ∉ Finset.univ.filter (M.lineGraph.Adj v ·) := by
          intro hcon
          rw [Finset.mem_filter] at hcon
          exact M.lineGraph.irrefl hcon.2
        have hss : Finset.univ.filter (M.lineGraph.Adj v ·) ⊂ Finset.univ :=
          Finset.ssubset_univ_iff.mpr (by
            intro hcon
            apply hmem
            rw [hcon]
            exact Finset.mem_univ v)
        have h1 : (Finset.univ.filter (M.lineGraph.Adj v ·)).card <
            (Finset.univ : Finset E).card :=
          Finset.card_lt_card hss
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
        exact lt_of_lt_of_le h1 (hlists v)
      obtain ⟨c, hc_mem, hc_proper⟩ :=
        exists_coloring_of_forall_lt M.lineGraph Finset.univ lists hbound
      exact ⟨SimpleGraph.Coloring.mk c
        (fun h => hc_proper _ (Finset.mem_univ _) _ (Finset.mem_univ _) h),
        fun v => hc_mem v (Finset.mem_univ v)⟩
    · have hEmpty' : IsEmpty E := ⟨fun e => hE ⟨e⟩⟩
      exact ⟨SimpleGraph.Coloring.mk (fun v => isEmptyElim v)
        (fun {v} _ => False.elim (isEmptyElim v)), fun v => isEmptyElim v⟩
  have hex : ∃ n, M.lineGraph.IsListColorable n := ⟨Nat.card E, hcolor⟩
  refine ⟨hcolor, Nat.find hex, ?_, ?_⟩
  · constructor
    · exact Nat.find_spec hex
    · intro r hr
      exact Nat.find_min hex hr
  · intro hEmpty
    have h0 : M.lineGraph.IsListColorable 0 := by
      intro C _ lists _
      exact ⟨SimpleGraph.Coloring.mk (fun v => isEmptyElim v)
        (fun {v} _ => False.elim (isEmptyElim v)), fun v => isEmptyElim v⟩
    exact Nat.le_zero.mp (Nat.find_min' hex h0)

end MathlibExt.GraphTheory.ListChromaticIndexWanted

namespace SimpleGraph.EdgeIndexedMultigraph

open MathlibExt.GraphTheory.ListChromaticIndexWanted (exists_listChromaticIndex)

/-- **List chromatic index of a loopless multigraph.** For a loopless multigraph $M$ with finite
edge set $E$, its list chromatic index is the least natural number $k$ such that every assignment
of finite lists of at least $k$ colors to the edges admits a proper coloring from those lists.
Distinct edges sharing an endpoint, including parallel edges, must receive different colors. The
value is zero when $E$ is empty.

Sources:
- R. Diestel, *Graph Theory*, 6th ed., chapter 5 preview,
  [§5.4, p. 134](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=12),
  defines the list chromatic index via the line graph for simple graphs. The natural-valued index
  for loopless multigraphs, including its value on the empty edge set, is defined here.
- O. V. Borodin, A. V. Kostochka and D. R. Woodall, *List Edge and List Total Colourings
  of Multigraphs*, J. Combin. Theory Ser. B 71 (1997), §1, p. 185. -/
noncomputable def listChromaticIndex {V E : Type*} [Finite E] (M : EdgeIndexedMultigraph V E) : ℕ :=
  (exists_listChromaticIndex M).2.choose

end SimpleGraph.EdgeIndexedMultigraph
