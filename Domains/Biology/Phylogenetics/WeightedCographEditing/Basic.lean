/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Order.SymmDiff

/-! # Weighted editing of relation graphs -/

open scoped ENNReal symmDiff
open Finset SimpleGraph

@[expose] public section

namespace Domains.Biology.Phylogenetics.WeightedCographEditing

variable {V : Type*}

/-- A cograph contains no induced path on four vertices. This is the same induced-containment
predicate used in Atlas's unweighted COGRAPH EDITING decision problem.

Source: Dondi, Lafond and El-Mabrouk, "Approximating the correction of weighted and unweighted
orthology and paralogy relations", [Relation graphs](https://doi.org/10.1186/s13015-017-0096-x). -/
def P4Free (G : SimpleGraph V) : Prop := ¬ (pathGraph 4).IsIndContained G

/-- Inducing on a subset preserves absence of an induced `P₄`.

Source: Dondi, Lafond and El-Mabrouk, [proof of Lemma 5](https://doi.org/10.1186/s13015-017-0096-x). -/
theorem P4Free.induce {G : SimpleGraph V} (h : P4Free G) (S : Set V) : P4Free (G.induce S) :=
  fun p => h (p.trans (Embedding.induce S).isIndContained)

/-- A gene-family relation graph and the weights of its unordered vertex pairs. An edge
asserts orthology. Distinct genes of the same species are nonadjacent and their pairs have
infinite weight. Between different species the pair weights are positive and finite.

Source: Dondi, Lafond and El-Mabrouk, [Relation graphs and Problem statements](https://doi.org/10.1186/s13015-017-0096-x). -/
structure Instance (V S : Type*) where
  /-- Species of each gene. -/
  species : V → S
  /-- The input relation graph. -/
  graph : SimpleGraph V
  /-- A weight for each unordered pair; diagonal values are not used. -/
  weight : Sym2 V → ℝ≥0∞
  /-- Two genes of the same species are never adjacent. -/
  noSameSpeciesEdge : ∀ x y, species x = species y → ¬ graph.Adj x y
  /-- A same-species off-diagonal pair cannot be changed at finite cost. -/
  sameSpeciesTop : ∀ x y, x ≠ y → species x = species y → weight s(x, y) = ⊤
  /-- Costs on the remaining distinct pairs are positive and finite. -/
  otherSpeciesWeight : ∀ x y, species x ≠ species y → 0 < weight s(x, y) ∧ weight s(x, y) < ⊤

variable [Fintype V]

/-- The finite set of unordered edges, using the standard `SimpleGraph.edgeFinset` without
requiring decidable adjacency at the call site.

Source: Dondi, Lafond and El-Mabrouk, [Problem statements](https://doi.org/10.1186/s13015-017-0096-x). -/
noncomputable def edges (G : SimpleGraph V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset

/-- Pairs inserted into the input graph in order to obtain `H`.

Source: Dondi, Lafond and El-Mabrouk, [Problem statements](https://doi.org/10.1186/s13015-017-0096-x). -/
noncomputable def inserted (G H : SimpleGraph V) : Finset (Sym2 V) := by
  classical
  exact edges H \ edges G

/-- Pairs deleted from the input graph in order to obtain `H`.

Source: Dondi, Lafond and El-Mabrouk, [Problem statements](https://doi.org/10.1186/s13015-017-0096-x). -/
noncomputable def removed (G H : SimpleGraph V) : Finset (Sym2 V) := inserted H G

/-- The cost of editing `G` into `H`: each altered unordered pair is charged once.

Source: Dondi, Lafond and El-Mabrouk, [MinWES and MinWEC](https://doi.org/10.1186/s13015-017-0096-x). -/
noncomputable def cost (w : Sym2 V → ℝ≥0∞) (G H : SimpleGraph V) : ℝ≥0∞ := by
  classical
  exact ∑ e ∈ symmDiff (edges G) (edges H), w e

/-- The objective is the sum of insertion and deletion costs, without double counting.

Source: Dondi, Lafond and El-Mabrouk, [MinWES and MinWEC](https://doi.org/10.1186/s13015-017-0096-x). -/
theorem cost_eq_inserted_add_removed (w : Sym2 V → ℝ≥0∞) (G H : SimpleGraph V) :
    cost w G H = (∑ e ∈ inserted G H, w e) + (∑ e ∈ removed G H, w e) := by
  classical
  unfold cost inserted removed
  rw [symmDiff_def, Finset.sum_union]
  · exact add_comm _ _
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_sdiff]
    exact fun _ h₁ h₂ => h₁.2 h₂.1

/-- A finite-cost correction of a relation graph never adds an orthology between distinct
same-species genes (and loops are excluded by the simple graph type).

Source: Dondi, Lafond and El-Mabrouk, [Problem statements and discussion after Lemma 3](https://doi.org/10.1186/s13015-017-0096-x). -/
theorem noSameSpeciesEdge_of_cost_lt_top {S : Type*} (I : Instance V S) {H : SimpleGraph V}
    (hc : cost I.weight I.graph H < ⊤) (x y : V) (hs : I.species x = I.species y) :
    ¬ H.Adj x y := by
  classical
  intro ha
  have he : s(x, y) ∈ symmDiff (edges I.graph) (edges H) := by
    rw [symmDiff_def, Finset.mem_union]
    apply Or.inr
    rw [Finset.mem_sdiff]
    exact ⟨SimpleGraph.mem_edgeFinset.mpr ha,
      fun h => I.noSameSpeciesEdge x y hs (SimpleGraph.mem_edgeFinset.mp h)⟩
  exact (ENNReal.sum_ne_top.mp hc.ne _ he) (I.sameSpeciesTop x y ha.ne hs)

/-- Cost restricted to changed pairs whose two endpoints lie in `Z`, using the original pair
weights. This represents the editing cost of the induced relation graphs on `Z`.

Source: Dondi, Lafond and El-Mabrouk, [Lemma 5](https://doi.org/10.1186/s13015-017-0096-x). -/
noncomputable def costOn (w : Sym2 V → ℝ≥0∞) (G H : SimpleGraph V) (Z : Finset V) : ℝ≥0∞ := by
  classical
  exact ∑ e ∈ symmDiff (edges G) (edges H) ∩ Z.sym2, w e

/-- The optimal `MinWES` value on the induced input graph on `Z`. The ambient graph `H`
represents only its restriction to `Z`; no edges outside `Z` affect admissibility or cost.

Source: Dondi, Lafond and El-Mabrouk, [MinWES and Lemma 5](https://doi.org/10.1186/s13015-017-0096-x). -/
noncomputable def optWESOn (w : Sym2 V → ℝ≥0∞) (G : SimpleGraph V) (Z : Finset V) : ℝ≥0∞ :=
  ⨅ H : {H : SimpleGraph V // P4Free (H.induce (Z : Set V))}, costOn w G H.val Z

omit [Fintype V] in
private theorem p4Free_induce_subset {G : SimpleGraph V} {X Z : Finset V} (hXZ : X ⊆ Z)
    (hZ : P4Free (G.induce (Z : Set V))) : P4Free (G.induce (X : Set V)) := by
  let e : (G.induce (X : Set V)) ↪g (G.induce (Z : Set V)) :=
    { toEmbedding := ⟨fun x => ⟨x.val, hXZ x.property⟩,
        fun _ _ eq => Subtype.ext (congrArg (fun z : (Z : Set V) => z.val) eq)⟩
      map_rel_iff' := Iff.rfl }
  exact fun p => hZ (p.trans e.isIndContained)

private theorem costOn_add_le (w : Sym2 V → ℝ≥0∞) (G H : SimpleGraph V)
    {X Y Z : Finset V} (hX : X ⊆ Z) (hY : Y ⊆ Z) (hXY : Disjoint X Y) :
    costOn w G H X + costOn w G H Y ≤ costOn w G H Z := by
  classical
  let E := symmDiff (edges G) (edges H)
  have mem {A : Finset V} {e : Sym2 V} : e ∈ A.sym2 ↔ ∀ v ∈ e, v ∈ A := by
    induction e using Sym2.inductionOn with | _ a b => simp
  have hd : Disjoint (E ∩ X.sym2) (E ∩ Y.sym2) := by
    rw [Finset.disjoint_left]
    intro e hx hy
    induction e using Sym2.inductionOn with
    | _ a b =>
      exact (Finset.disjoint_left.mp hXY) (mem.mp (Finset.mem_inter.mp hx).2 a (by simp))
        (mem.mp (Finset.mem_inter.mp hy).2 a (by simp))
  change (∑ e ∈ E ∩ X.sym2, w e) + (∑ e ∈ E ∩ Y.sym2, w e) ≤ ∑ e ∈ E ∩ Z.sym2, w e
  rw [← Finset.sum_union hd]
  apply Finset.sum_le_sum_of_subset
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).1,
      mem.mpr (fun v hv => hX (mem.mp (Finset.mem_inter.mp he).2 v hv))⟩
  · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).1,
      mem.mpr (fun v hv => hY (mem.mp (Finset.mem_inter.mp he).2 v hv))⟩

/-- The optimum for the whole induced instance pays at least the sum of the two optima on
disjoint subsets. In particular this applies to a partition into `X` and `Y`.

Source: Dondi, Lafond and El-Mabrouk, [Lemma 5](https://doi.org/10.1186/s13015-017-0096-x).

The formulation for disjoint subsets not necessarily covering `Z` is derived here by ignoring
the remaining nonnegative costs. -/
theorem optWESOn_superadditive (w : Sym2 V → ℝ≥0∞) (G : SimpleGraph V)
    {X Y Z : Finset V} (hX : X ⊆ Z) (hY : Y ⊆ Z) (hXY : Disjoint X Y) :
    optWESOn w G X + optWESOn w G Y ≤ optWESOn w G Z := by
  refine le_iInf fun H => ?_
  have hX' : P4Free (H.val.induce (X : Set V)) := p4Free_induce_subset hX H.property
  have hY' : P4Free (H.val.induce (Y : Set V)) := p4Free_induce_subset hY H.property
  have hx : optWESOn w G X ≤ costOn w G H.val X :=
    iInf_le (fun K : {K : SimpleGraph V // P4Free (K.induce (X : Set V))} => costOn w G K.val X)
      ⟨H.val, hX'⟩
  have hy : optWESOn w G Y ≤ costOn w G H.val Y :=
    iInf_le (fun K : {K : SimpleGraph V // P4Free (K.induce (Y : Set V))} => costOn w G K.val Y)
      ⟨H.val, hY'⟩
  exact (add_le_add hx hy).trans (costOn_add_le w G H.val hX hY hXY)

end Domains.Biology.Phylogenetics.WeightedCographEditing
