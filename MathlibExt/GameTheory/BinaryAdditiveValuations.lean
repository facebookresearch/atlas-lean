/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import MathlibExt.GameTheory.FairDivision.Indivisible

/-!
# Binary additive valuations

Desired-good counts and the bipartite incidence representation in the existing fair-division
model. `IsBinary` says every singleton value is zero or one; `desiredGoods` collects the goods
an agent values at one. The main theorem `binaryAdditiveValuations_iff` says that a profile on
finite agents and goods is binary if and only if its values are nonnegative, `bundleValue` and
`value` count desired goods, and it has a unique bipartite incidence graph whose edges mark
desired goods and whose edge indicators are the singleton values.

## References

* D. Halpern, A. D. Procaccia, A. Psomas, and N. Shah, *Fair Division with Binary Valuations:
  One Rule to Rule Them All*, WINE 2020, arXiv:2007.06073.
* A. Darmann and J. Schauer, *Maximizing Nash product social welfare in allocating indivisible
  goods*, European Journal of Operational Research 247(2) (2015).
-/

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.Indivisible

@[expose] public section

/-- An additive valuation profile is binary (dichotomous) if every singleton value is zero
or one. -/
def IsBinary {ι γ : Type*} (v : ι → γ → ℝ) : Prop :=
  ∀ i g, v i g = 0 ∨ v i g = 1

open Classical in
/-- The goods that agent `i` values at one. -/
noncomputable def desiredGoods {ι γ : Type*} [Fintype γ] (v : ι → γ → ℝ)
    (i : ι) : Finset γ :=
  Finset.univ.filter (fun g => v i g = 1)

/-- Membership in `desiredGoods` unfolds to the singleton value being one. -/
private theorem mem_desiredGoods {ι γ : Type*} [Fintype γ] (v : ι → γ → ℝ)
    (i : ι) (g : γ) : g ∈ desiredGoods v i ↔ v i g = 1 := by
  simp [desiredGoods]

/-- Binary singleton valuations are nonnegative. -/
private theorem nonneg_of_binary {ι γ : Type*} (v : ι → γ → ℝ)
    (h : IsBinary v) : ∀ i g, 0 ≤ v i g := by
  intro i g
  rcases h i g with h0 | h1
  · simp [h0]
  · simp [h1]

open Classical in
/-- Under binary valuations, `bundleValue` counts the desired goods in the bundle. -/
private theorem bundleValue_eq_card {ι γ : Type*} [Fintype γ] [DecidableEq γ]
    (v : ι → γ → ℝ) (h : IsBinary v) (i : ι) (S : Finset γ) :
    bundleValue v i S = ((S ∩ desiredGoods v i).card : ℝ) := by
  have hval : ∀ g ∈ S, v i g = (if v i g = 1 then (1 : ℝ) else 0) := by
    intro g _
    by_cases hg : v i g = 1
    · simp [hg]
    · have h0 : v i g = 0 := by
        rcases h i g with h0 | h1
        · exact h0
        · exact absurd h1 hg
      simp [h0]
  have hsum : ∑ g ∈ S, v i g = ∑ g ∈ S, (if v i g = 1 then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl hval
  have hfilter : ∑ g ∈ S, (if v i g = 1 then (1 : ℝ) else 0)
      = ∑ _g ∈ S.filter (fun g => v i g = 1), (1 : ℝ) := by
    rw [← Finset.sum_filter]
  have hconst : (∑ _g ∈ S.filter (fun g => v i g = 1), (1 : ℝ))
      = ((S.filter (fun g => v i g = 1)).card : ℝ) := by
    simp
  have hinter : S ∩ desiredGoods v i = S.filter (fun g => v i g = 1) := by
    ext g
    simp [desiredGoods, Finset.mem_inter, Finset.mem_filter]
  unfold bundleValue
  rw [hsum, hfilter, hconst, hinter]

/-- Adjacency of the incidence graph: cross edges exactly at value-one singletons. -/
private def GAdj {ι γ : Type*} (v : ι → γ → ℝ) (x y : ι ⊕ γ) : Prop :=
  match x, y with
  | .inl i, .inr g => v i g = 1
  | .inr g, .inl i => v i g = 1
  | _, _ => False

/-- The bipartite incidence graph of a valuation profile. -/
private def graphOf {ι γ : Type*} (v : ι → γ → ℝ) : SimpleGraph (ι ⊕ γ) where
  Adj := GAdj v
  symm := ⟨fun x y h => by
    cases x with
    | inl i =>
      cases y with
      | inl j => exact (h.elim)
      | inr g => exact h
    | inr g =>
      cases y with
      | inl i => exact h
      | inr h_ => exact (h.elim)⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl i => exact h
    | inr g => exact h⟩

/-- The incidence graph has no agent-agent edges. -/
private theorem graphOf_not_adj_inl_inl {ι γ : Type*} (v : ι → γ → ℝ)
    (i j : ι) : ¬ (graphOf v).Adj (.inl i) (.inl j) := id

/-- The incidence graph has no good-good edges. -/
private theorem graphOf_not_adj_inr_inr {ι γ : Type*} (v : ι → γ → ℝ)
    (g h : γ) : ¬ (graphOf v).Adj (.inr g) (.inr h) := id

/-- The complete bipartite graph has no left-left edges. -/
private theorem complete_not_adj_inl_inl {ι γ : Type*} (i j : ι) :
    ¬ (completeBipartiteGraph ι γ).Adj (.inl i) (.inl j) := by
  simp [completeBipartiteGraph_adj]

/-- The complete bipartite graph has no right-right edges. -/
private theorem complete_not_adj_inr_inr {ι γ : Type*} (g h : γ) :
    ¬ (completeBipartiteGraph ι γ).Adj (.inr g) (.inr h) := by
  simp [completeBipartiteGraph_adj]

/-- The incidence graph is a subgraph of the complete bipartite graph. -/
private theorem graphOf_le {ι γ : Type*} (v : ι → γ → ℝ) :
    graphOf v ≤ completeBipartiteGraph ι γ := by
  intro x y h
  cases x with
  | inl i =>
    cases y with
    | inl j => exact ((graphOf_not_adj_inl_inl v i j h).elim)
    | inr g => simp [completeBipartiteGraph_adj]
  | inr g =>
    cases y with
    | inl i => simp [completeBipartiteGraph_adj]
    | inr h_ => exact ((graphOf_not_adj_inr_inr v g h_ h).elim)

open Classical in
/-- For a binary profile, the incidence graph is adjacent exactly at desired goods, and
its edge indicators are the singleton values. -/
private theorem graphOf_spec {ι γ : Type*} [Fintype γ] (v : ι → γ → ℝ)
    (hbin : IsBinary v) (i : ι) (g : γ) :
    ((graphOf v).Adj (.inl i) (.inr g) ↔ g ∈ desiredGoods v i) ∧
    v i g = (if (graphOf v).Adj (.inl i) (.inr g) then 1 else 0) := by
  have hadj : (graphOf v).Adj (.inl i) (.inr g) ↔ v i g = 1 := Iff.rfl
  have hmem : g ∈ desiredGoods v i ↔ v i g = 1 := mem_desiredGoods v i g
  refine ⟨hadj.trans hmem.symm, ?_⟩
  by_cases h : (graphOf v).Adj (.inl i) (.inr g)
  · simp [h, (hadj.mp h)]
  · have hne : v i g ≠ 1 := mt hadj.mp h
    have h0 : v i g = 0 := by
      rcases hbin i g with h0 | h1
      · exact h0
      · exact absurd h1 hne
    simp [h, h0]

open Classical in
/-- For a binary profile, the bipartite incidence representation exists and is unique. -/
private theorem graph_exists_unique {ι γ : Type*} [Fintype γ] (v : ι → γ → ℝ)
    (hbin : IsBinary v) :
    ∃! G : SimpleGraph (ι ⊕ γ),
      G ≤ completeBipartiteGraph ι γ ∧
      ∀ (i : ι) (g : γ),
        (G.Adj (Sum.inl i) (Sum.inr g) ↔ g ∈ desiredGoods v i) ∧
        v i g = if G.Adj (Sum.inl i) (Sum.inr g) then 1 else 0 := by
  refine ⟨graphOf v, ⟨graphOf_le v, fun i g => graphOf_spec v hbin i g⟩, ?_⟩
  intro G' hG'
  obtain ⟨hle, hspec⟩ := hG'
  have hle' := SimpleGraph.le_iff_adj.mp hle
  apply SimpleGraph.ext
  funext x y
  apply propext
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      have hn : ¬ G'.Adj (.inl i) (.inl j) :=
        fun hj => complete_not_adj_inl_inl i j (hle' _ _ hj)
      exact iff_of_false hn (graphOf_not_adj_inl_inl v i j)
    | inr g =>
      have h1 : G'.Adj (.inl i) (.inr g) ↔ g ∈ desiredGoods v i := (hspec i g).1
      have h2 : (graphOf v).Adj (.inl i) (.inr g) ↔ g ∈ desiredGoods v i :=
        (graphOf_spec v hbin i g).1
      exact h1.trans h2.symm
  | inr g =>
    cases y with
    | inl i =>
      have h1 : G'.Adj (.inl i) (.inr g) ↔ (graphOf v).Adj (.inl i) (.inr g) := by
        have ha : G'.Adj (.inl i) (.inr g) ↔ g ∈ desiredGoods v i := (hspec i g).1
        have hb : (graphOf v).Adj (.inl i) (.inr g) ↔ g ∈ desiredGoods v i :=
          (graphOf_spec v hbin i g).1
        exact ha.trans hb.symm
      exact (G'.adj_comm _ _).trans (h1.trans ((graphOf v).adj_comm _ _).symm)
    | inr h_ =>
      have hn : ¬ G'.Adj (.inr g) (.inr h_) :=
        fun hj => complete_not_adj_inr_inr g h_ (hle' _ _ hj)
      exact iff_of_false hn (graphOf_not_adj_inr_inr v g h_)

open Classical in
/-- **Binary additive valuations and their incidence representation.** For finite agents and
goods, binary singleton valuations are nonnegative, and the existing additive `bundleValue`
equals the number of desired goods in a bundle. Under any allocation, the existing `value`
counts the desired goods received. Equivalently, the profile is represented by a unique simple
graph on agents and goods with edges only between the two sides: an agent and a good are
adjacent exactly when the good is desired, and singleton values are the edge indicators.

Sources: D. Halpern, A. D. Procaccia, A. Psomas, and N. Shah, *Fair Division with Binary
Valuations: One Rule to Rule Them All*, WINE 2020, arXiv:2007.06073; A. Darmann and J. Schauer,
*Maximizing Nash product social welfare in allocating indivisible goods*, European Journal of
Operational Research 247(2) (2015). -/
public theorem binaryAdditiveValuations_iff {ι γ : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq ι] [DecidableEq γ] (v : ι → γ → ℝ) :
    IsBinary v ↔
      (∀ i g, 0 ≤ v i g) ∧
      (∀ (i : ι) (S : Finset γ),
        bundleValue v i S = ((S ∩ desiredGoods v i).card : ℝ)) ∧
      (∀ (A : γ → ι) (i : ι),
        value v A i = (((bundle A i) ∩ desiredGoods v i).card : ℝ)) ∧
      ∃! G : SimpleGraph (ι ⊕ γ),
        G ≤ completeBipartiteGraph ι γ ∧
        ∀ (i : ι) (g : γ),
          (G.Adj (Sum.inl i) (Sum.inr g) ↔ g ∈ desiredGoods v i) ∧
          v i g = if G.Adj (Sum.inl i) (Sum.inr g) then 1 else 0 := by
  constructor
  · intro hbin
    refine ⟨nonneg_of_binary v hbin, fun i S => bundleValue_eq_card v hbin i S,
      fun A i => bundleValue_eq_card v hbin i (bundle A i),
      graph_exists_unique v hbin⟩
  · rintro ⟨-, _, _, G, ⟨-, hspec⟩, -⟩
    intro i g
    have hvg := (hspec i g).2
    by_cases h : G.Adj (.inl i) (.inr g)
    · have h1 : v i g = 1 := by simpa [h] using hvg
      exact Or.inr h1
    · have h0 : v i g = 0 := by simpa [h] using hvg
      exact Or.inl h0

end

end MathlibExt.GameTheory.FairDivision.Indivisible
