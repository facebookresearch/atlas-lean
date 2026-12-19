/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matching.EndpointDeletion
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Data.Finset.Sum
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Combinatorics.Hall.Finite

/-!
# Maximum matching in a Ferrers graph

Number the rows in order of nondecreasing neighborhoods. After a prefix of rows, the
remaining rows and all columns touched by that prefix cover the edges. A matching on a
suffix of rows makes one of these upper bounds sharp.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Matching.Ferrers

open SimpleGraph

variable {m : ℕ} {R : Type*}

/-- **The bipartite incidence graph of row neighborhoods.** The two vertex classes are
rows and columns; a row is adjacent precisely to its prescribed columns. When the rows
are ordered by inclusion their neighborhoods form a Ferrers diagram, up to relabeling the
columns and reversing the row order. Empty rows or unused columns are permitted.

Source: Corso and Nagel, [§1, pp. 1–2](https://arxiv.org/pdf/math/0609371v1#page=1), for
Ferrers graphs with the opposite row order and positive extreme rows and columns. -/
def rowGraph (N : Fin m → Finset R) : SimpleGraph (Fin m ⊕ R) where
  Adj
    | .inl i, .inr r => r ∈ N i
    | .inr r, .inl i => r ∈ N i
    | _, _ => False
  symm := ⟨by rintro (i | r) (j | s) h <;> exact h⟩
  loopless := ⟨by rintro (i | r) h <;> exact h⟩

/-- **Cost of a Ferrers prefix cut.** At prefix length zero the cost is the number of
rows. After row `i` (zero-based), it is the number of later rows plus the size of row `i`.
For nested neighborhoods, that row contains the entire prefix's column neighborhood.

Source: Corso and Nagel, [Corollary 2.2, p. 7](https://arxiv.org/pdf/math/0609371v1#page=7),
for these boundary sizes with reversed row order in the height formula for a Ferrers ideal. -/
def cutCost (N : Fin m → Finset R) : Fin (m + 1) → ℕ :=
  Fin.cases m fun i => m - (i.val + 1) + (N i).card

/-- **Minimum prefix-cut cost.** Minimize the number of rows to the right of the cut plus
the number of columns in the final prefix row, over all prefix lengths including zero.
The empty row family has the single cut of cost zero.

Source: Corso and Nagel, [Corollary 2.2, p. 7](https://arxiv.org/pdf/math/0609371v1#page=7),
for the corresponding boundary minimum in the edge-ideal setting. -/
def minCutCost (N : Fin m → Finset R) : ℕ :=
  (Finset.univ.image (cutCost N)).min' (Finset.univ_nonempty.image _)

/-- **A prefix vertex-cover candidate.** At the empty prefix take all rows. At a nonempty
prefix take all later rows and the columns of the last row of the prefix. Under nesting,
each edge from an earlier row ends in one of those columns.

Source: Corso and Nagel, [Theorem 2.1, pp. 4–5](https://arxiv.org/pdf/math/0609371v1#page=4),
for the boundary row and column sets in the Ferrers-ideal decomposition. The graph cover
and matching certificates are proved here. -/
def prefixCover (N : Fin m → Finset R) : Fin (m + 1) → Finset (Fin m ⊕ R) :=
  Fin.cases (Finset.univ.disjSum ∅) fun i => (Finset.Ioi i).disjSum (N i)

/-- **The prefix cover has the claimed cut cost.** Rows and columns belong to distinct
vertex classes, so their contributions add even when the two types of labels coincide.

Source: Corso and Nagel, [Corollary 2.2, p. 7](https://arxiv.org/pdf/math/0609371v1#page=7),
for the boundary sizes; the finite-set cardinality is computed here. -/
theorem card_prefixCover (N : Fin m → Finset R) (p : Fin (m + 1)) :
    (prefixCover N p).card = cutCost N p := by
  cases p using Fin.cases with
  | zero => simp [prefixCover, cutCost]
  | succ i => simp [prefixCover, cutCost, Fin.card_Ioi, Nat.sub_sub, Nat.add_comm 1]

/-- **Every prefix cut covers the Ferrers graph.** If neighborhoods are nested in row
order, the associated row and column set meets every edge.

Source: Corso and Nagel, [Theorem 2.1, pp. 4–5](https://arxiv.org/pdf/math/0609371v1#page=4),
for the boundary sets; the vertex-cover property for this presentation is proved here. -/
theorem isVertexCover_prefixCover (N : Fin m → Finset R) (nested : Monotone N) (p : Fin (m + 1)) :
    (rowGraph N).IsVertexCover (prefixCover N p : Set (Fin m ⊕ R)) := by
  have cross (i : Fin m) (r : R) (hr : r ∈ N i) :
      Sum.inl i ∈ prefixCover N p ∨ Sum.inr r ∈ prefixCover N p := by
    cases p using Fin.cases with
    | zero => simp [prefixCover]
    | succ j =>
      by_cases h : j < i
      · exact Or.inl (by simp [prefixCover, h])
      · exact Or.inr (by simpa [prefixCover] using nested (le_of_not_gt h) hr)
  rintro (i | r) (j | s) h
  · exact h.elim
  · exact cross i s h
  · exact (cross j r h).symm
  · exact h.elim

private theorem select_last_rows {R : Type*} {m k : ℕ} (N : Fin m → Finset R)
    (hkm : k ≤ m) (hcard : ∀ i : Fin m, k ≤ (m - 1 - i.val) + (N i).card) :
    ∃ (row : Fin k ↪ Fin m) (col : Fin k ↪ R),
      (∀ j, (row j).val = m - k + j.val) ∧ ∀ j, col j ∈ N (row j) := by
  classical
  let row : Fin k ↪ Fin m :=
    { toFun := fun j ↦ ⟨m - k + j.val, by have := j.isLt; omega⟩
      inj' := fun a b h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)) }
  have hsize (j : Fin k) : j.val + 1 ≤ (N (row j)).card := by
    have h := hcard (row j)
    change k ≤ (m - 1 - (m - k + j.val)) + (N (row j)).card at h
    have := j.isLt
    omega
  have hall (s : Finset (Fin k)) : s.card ≤ (s.biUnion fun j ↦ N (row j)).card := by
    obtain hs | hs := s.eq_empty_or_nonempty
    · simp [hs]
    let t := s.max' hs
    calc
      s.card ≤ (Finset.Iic t).card := Finset.card_le_card fun j hj ↦
        Finset.mem_Iic.mpr (s.le_max' j hj)
      _ = t.val + 1 := Fin.card_Iic t
      _ ≤ (N (row t)).card := hsize t
      _ ≤ _ := Finset.card_le_card <|
        Finset.subset_biUnion_of_mem (fun j ↦ N (row j)) (s.max'_mem hs)
  obtain ⟨f, hfinj, hf⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun j ↦ N (row j))).mp hall
  exact ⟨row, ⟨f, hfinj⟩, fun _ ↦ rfl, hf⟩

/-- **An indexed family of disjoint row–column edges gives a matching.** Choose `k` edges
with pairwise distinct row labels and pairwise distinct column labels. As edges of a simple
graph on the sum of the row and column types, exactly those edges form a matching of size `k`.

Source: Cotardo, Gruica and Ravagnani, [§1, Definition 1.3, p. 3](https://arxiv.org/pdf/2312.02508v1#page=3),
for the nonattacking-rook model. The matching subgraph witness is constructed here. -/
theorem exists_matching_of_paired_embeddings {L R : Type*} {k : ℕ}
    (G : SimpleGraph (L ⊕ R)) (row : Fin k ↪ L) (col : Fin k ↪ R)
    (h : ∀ j, G.Adj (.inl (row j)) (.inr (col j))) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k ∧
      M.edgeSet = Set.range (fun j => s(Sum.inl (row j), Sum.inr (col j))) := by
  let e (j : Fin k) : Sym2 (L ⊕ R) := s(.inl (row j), .inr (col j))
  let M : G.Subgraph := {
    verts := Set.range (fun j => Sum.inl (row j)) ∪ Set.range (fun j => Sum.inr (col j))
    Adj v w := ∃ j, (v = .inl (row j) ∧ w = .inr (col j)) ∨
      (v = .inr (col j) ∧ w = .inl (row j))
    adj_sub := by
      rintro v w ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact h j
      · exact (h j).symm
    edge_vert := by
      rintro v w ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨j, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
    symm := ⟨by
      rintro v w ⟨j, hp | hp⟩
      · exact ⟨j, Or.inr ⟨hp.2, hp.1⟩⟩
      · exact ⟨j, Or.inl ⟨hp.2, hp.1⟩⟩⟩ }
  refine ⟨M, ?_, ?_⟩
  · rintro v (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨.inr (col i), ⟨i, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      rintro w ⟨j, ⟨hr, hw⟩ | ⟨hr, _⟩⟩
      · obtain rfl := row.injective (Sum.inl.inj hr)
        exact hw
      · cases hr
    · refine ⟨.inl (row i), ⟨i, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
      rintro w ⟨j, ⟨hc, _⟩ | ⟨hc, hw⟩⟩
      · cases hc
      · obtain rfl := col.injective (Sum.inr.inj hc)
        exact hw
  · have hedge : M.edgeSet = Set.range e := by
      apply Set.ext
      intro x
      refine Sym2.ind (fun v w => ?_) x
      rw [SimpleGraph.Subgraph.mem_edgeSet]
      constructor
      · rintro ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨j, rfl⟩
        · exact ⟨j, Sym2.eq_swap⟩
      · rintro ⟨j, hj⟩
        rcases Sym2.eq_iff.mp hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> subst v <;> subst w
        · exact ⟨j, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨j, Or.inr ⟨rfl, rfl⟩⟩
    have he : Function.Injective e := by
      intro i j hij
      simpa [e, Sym2.eq_iff, row.injective.eq_iff, col.injective.eq_iff] using hij
    exact ⟨by rw [hedge, Set.ncard_range_of_injective he, Nat.card_fin], hedge⟩

-- An edge of a matching can be recovered from either endpoint. Choosing, for each
-- matching edge, an endpoint in the vertex cover gives an injection into that cover.
private theorem weakDual {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hm : M.IsMatching) {C : Finset V} (hc : G.IsVertexCover (C : Set V)) :
    M.edgeSet.ncard ≤ C.card := by
  classical
  have hits (e : M.edgeSet) : ∃ x : C, ∃ hx : (x : V) ∈ M.verts, hm.toEdge ⟨x, hx⟩ = e := by
    obtain ⟨⟨a, b⟩, he⟩ := e
    have adj : M.Adj a b := SimpleGraph.Subgraph.mem_edgeSet.mp he
    rcases hc (M.adj_sub adj) with ha | hb
    · exact ⟨⟨a, ha⟩, adj.fst_mem, hm.toEdge_eq_of_adj adj⟩
    · refine ⟨⟨b, hb⟩, adj.snd_mem, ?_⟩
      apply Subtype.ext
      rw [hm.toEdge_eq_of_adj adj.symm]
      exact Sym2.eq_swap
  choose f mem edge using hits
  have inj : Function.Injective f := by
    intro e d eq; rw [← edge e, ← edge d]
    apply congrArg hm.toEdge
    apply Subtype.ext
    exact congrArg (fun x : C => (x : V)) eq
  calc
    M.edgeSet.ncard = Nat.card M.edgeSet := rfl
    _ ≤ Nat.card C := Nat.card_le_card_of_injective f inj
    _ = C.card := by simp

private theorem cost_min_le (N : Fin m → Finset R) (p : Fin (m + 1)) :
    minCutCost N ≤ cutCost N p :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem (cutCost N) (Finset.mem_univ p))

private theorem optimal_prefix (N : Fin m → Finset R) : ∃ p, cutCost N p = minCutCost N := by
  have h := Finset.min'_mem (Finset.univ.image (cutCost N)) (Finset.univ_nonempty.image _)
  obtain ⟨p, _, eq⟩ := Finset.mem_image.mp h
  exact ⟨p, eq⟩

/-- **Attainable matching sizes in a Ferrers graph.** A matching with exactly `k` edges
exists if and only if every prefix cut has cost at least `k`. In the sufficient direction
one can match the last `k` rows to distinct columns; in the necessary direction each
matching is bounded by each prefix vertex cover.

Source: Corso and Nagel, [§1 and Corollary 2.2, pp. 1 and 7](https://arxiv.org/pdf/math/0609371v1#page=7),
for Ferrers graphs and the boundary expression for edge-ideal height. The matching
criterion and its witnesses are proved here directly on the graph. -/
theorem exists_matching_card_iff (N : Fin m → Finset R) (nested : Monotone N) (k : ℕ) :
    (∃ M : (rowGraph N).Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k) ↔
      ∀ p, k ≤ cutCost N p := by
  constructor
  · rintro ⟨M, hm, rfl⟩ p
    rw [← card_prefixCover]
    exact weakDual hm (isVertexCover_prefixCover N nested p)
  · intro allCuts
    have km : k ≤ m := by simpa [cutCost] using allCuts 0
    have steps (i : Fin m) : k ≤ m - 1 - i.val + (N i).card := by
      have h := allCuts i.succ
      simpa [cutCost, Nat.sub_sub, Nat.add_comm 1] using h
    obtain ⟨row, col, _, good⟩ := select_last_rows N km steps
    obtain ⟨M, hm, size, _⟩ := exists_matching_of_paired_embeddings (rowGraph N) row col good
    exact ⟨M, hm, size⟩

/-- **Matching number of a Ferrers graph by prefix cuts.** For nested row neighborhoods,
the maximum number of disjoint edges is the minimum of `m − p + dₚ` over prefix lengths
`0 ≤ p ≤ m`, where `d₀ = 0` and `dₚ` for positive `p` is the size of the prefix’s final
row. Ties, empty rows, isolated columns, and the graph with no rows are allowed.

Source: Corso and Nagel, [Corollary 2.2, p. 7](https://arxiv.org/pdf/math/0609371v1#page=7),
for the corresponding boundary formula for Ferrers-ideal height with descending row sizes.
The equality for the graph matching number is proved here. -/
theorem matchingNum_eq_minCutCost [Finite R] (N : Fin m → Finset R) (nested : Monotone N) :
    matchingNum (rowGraph N) = minCutCost N := by
  obtain ⟨M, hm⟩ := exists_maximum_matching (rowGraph N)
  obtain ⟨p, hp⟩ := optimal_prefix N
  have upper := ((exists_matching_card_iff N nested M.edgeSet.ncard).mp ⟨M, hm.1, rfl⟩) p
  obtain ⟨L, hl, size⟩ := (exists_matching_card_iff N nested _).mpr (cost_min_le N)
  have lower := ncard_le_matchingNum hl
  rw [hp, hm.ncard_eq_matchingNum] at upper
  exact le_antisymm upper (size ▸ lower)

/-- **Optimal matching and prefix vertex cover.** Some prefix supplies a vertex cover
whose size equals the number of edges of a maximum matching; no vertex cover is smaller.
The two witnesses refer to the same row–column graph.

Source: Corso and Nagel, [Theorem 2.1 and Corollary 2.2, pp. 4–7](https://arxiv.org/pdf/math/0609371v1#page=4),
for the Ferrers boundary expression. The joint graph certificate is derived here. -/
theorem exists_optimal_matching_prefixCover [Finite R] (N : Fin m → Finset R)
    (nested : Monotone N) :
    ∃ (M : (rowGraph N).Subgraph) (p : Fin (m + 1)), IsMaximumMatching (rowGraph N) M ∧
      (rowGraph N).IsVertexCover (prefixCover N p : Set (Fin m ⊕ R)) ∧
      M.edgeSet.ncard = (prefixCover N p).card ∧
      ∀ C : Finset (Fin m ⊕ R), (rowGraph N).IsVertexCover (C : Set (Fin m ⊕ R)) →
        (prefixCover N p).card ≤ C.card := by
  obtain ⟨M, hm⟩ := exists_maximum_matching (rowGraph N)
  obtain ⟨p, hp⟩ := optimal_prefix N
  have equal : M.edgeSet.ncard = (prefixCover N p).card := by
    rw [hm.ncard_eq_matchingNum, matchingNum_eq_minCutCost N nested, card_prefixCover, hp]
  refine ⟨M, p, hm, isVertexCover_prefixCover N nested p, equal, ?_⟩
  intro C hC; rw [← equal]; exact weakDual hm.1 hC

end MathlibExt.Combinatorics.Matching.Ferrers
