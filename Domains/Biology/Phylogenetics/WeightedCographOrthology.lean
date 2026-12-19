/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CographEditingDefs
public import Domains.Biology.ComputationalBiology.LCAReconciliationLcaOptimal
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Data.Finset.Sym

/-!
# Weighted corrections of orthology relation graphs

An edge represents an orthology prediction. In MinWES an edited graph may neither join genes of
one species nor contain an induced four-vertex path. Induced subproblems use the original gene
names and pair weights: only pairs with both ends in the chosen block contribute to its cost.
-/

@[expose] public section

namespace OrthologyEditing

open scoped ENNReal symmDiff
open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted
open MetaMathlibExt.Complexity.NPComplete.CographEditing

open Classical in
/-- The cost of editing a simple graph `R` to `H` on a finite gene set `Z` is the sum of `w`
 over the unordered pairs in `Z` that belong to exactly one edge set. Loops contribute nothing.
 Weights are extended nonnegative reals; the orthology problem assigns infinity to same-species
 pairs. The formula also permits zero weights.

Sources: Dondi, Lafond and El-Mabrouk (2017), “Problem statements”,
 doi:10.1186/s13015-017-0096-x. -/
noncomputable def editCost {V : Type*} (R H : SimpleGraph V) (w : Sym2 V → ℝ≥0∞)
    (Z : Finset V) : ℝ≥0∞ :=
  ∑ e ∈ Z.sym2, if e ∈ symmDiff R.edgeSet H.edgeSet then w e else 0

/-- For two simple graphs on a finite vertex type, unit costs on the full vertex set count the
 unordered pairs in the symmetric difference of their edge sets.

Sources: Derived here from the edge-editing objective of Dondi, Lafond and El-Mabrouk (2017),
 “Problem statements”, doi:10.1186/s13015-017-0096-x. -/
theorem editCost_unit {V : Type*} [Fintype V] (R H : SimpleGraph V) :
    editCost R H (fun _ => 1) Finset.univ = ((symmDiff R.edgeSet H.edgeSet).ncard : ℝ≥0∞) := by
  classical
  let D := symmDiff R.edgeSet H.edgeSet
  have h : Finset.univ.filter (fun e => e ∈ D) = D.toFinset := by ext e; simp
  change (∑ e ∈ (Finset.univ : Finset V).sym2, if e ∈ D then (1 : ℝ≥0∞) else 0) = _
  rw [Finset.sym2_univ, ← Finset.sum_filter, h]
  simp [D, Set.ncard_eq_toFinset_card']

/-- For an encoded unweighted cograph-editing instance, feasibility is equivalent to a simple
 graph on the same vertices with no induced four-vertex path and unit edit cost at most the budget.
 This equivalence concerns the feasibility predicate, not the separate encoding-validity check.

Sources: Derived here from Dondi, Lafond and El-Mabrouk (2017), “Problem statements”,
 doi:10.1186/s13015-017-0096-x, and Liu et al. (2012), doi:10.1016/j.tcs.2011.11.040. -/
theorem cographEditingFeasible_iff_unitCost (i : CographEditingInstance) :
    CographEditingFeasible i ↔ ∃ H : SimpleGraph (Fin i.1),
      editCost (Graph i) H (fun _ => 1) Finset.univ ≤ (i.2.2 : ℝ≥0∞) ∧
        ¬ (SimpleGraph.pathGraph 4).IsIndContained H := by
  simp only [CographEditingFeasible, editCost_unit, Nat.cast_le]

/-- The MinWES optimum on a finite gene block `Z` is the infimum of the costs of editing `R`
 on that block to a graph with neither same-species edges (under `species`) nor an induced `P₄`.
 A candidate is specified on the ambient vertex type but only its restriction to `Z` matters.
 For an input relation graph `R`, same-species pairs are nonedges and have infinite weight; the
 formula makes sense for arbitrary simple graphs and extended nonnegative weights as well.

Sources: Dondi, Lafond and El-Mabrouk (2017), “Minimum weighted editing for satisfiability” and
 the notation preceding Lemma 4, doi:10.1186/s13015-017-0096-x. -/
noncomputable def minWES {V S : Type*} (species : V → S) (R : SimpleGraph V)
    (w : Sym2 V → ℝ≥0∞) (Z : Finset V) : ℝ≥0∞ :=
  ⨅ H : SimpleGraph V, ⨅ (_ : (¬ (SimpleGraph.pathGraph 4).IsIndContained (H.induce (Z : Set V))) ∧
    ∀ x ∈ Z, ∀ y ∈ Z, H.Adj x y → species x ≠ species y), editCost R H w Z

/-- For finite disjoint gene sets `X` and `Y`, the sum of their two induced MinWES optima is at
 most the optimum on their union. The input consists of a species map, a simple graph and
 extended nonnegative unordered-pair weights. The extensions to empty blocks and to input graphs
 with same-species edges are derived here; the weights may also be zero or infinite.

Sources: Dondi, Lafond and El-Mabrouk (2017), Lemma 5, doi:10.1186/s13015-017-0096-x. -/
theorem minWES_superadditive {V S : Type*} [DecidableEq V] (species : V → S) (R : SimpleGraph V)
    (w : Sym2 V → ℝ≥0∞) {X Y : Finset V} (hXY : Disjoint X Y) :
    minWES species R w X + minWES species R w Y ≤ minWES species R w (X ∪ Y) := by
  classical
  apply le_iInf
  intro H
  apply le_iInf
  rintro ⟨hp, hs⟩
  have bound (Z : Finset V) (hz : Z ⊆ X ∪ Y) : minWES species R w Z ≤ editCost R H w Z := by
    refine iInf_le_of_le H (iInf_le _ ⟨?_, ?_⟩)
    · intro he
      have incl : (Z : Set V) ⊆ (↑(X ∪ Y) : Set V) := hz
      exact hp (he.trans (H.induceHomOfLE incl).isIndContained)
    · exact fun x hx y hy => hs x (hz hx) y (hz hy)
  apply (add_le_add (bound X Finset.subset_union_left) (bound Y Finset.subset_union_right)).trans
  have hpair : Disjoint X.sym2 Y.sym2 := Finset.disjoint_left.mpr fun e hx hy =>
    Finset.disjoint_left.mp hXY (Finset.mem_sym2_iff.mp hx _ e.out_fst_mem)
      (Finset.mem_sym2_iff.mp hy _ e.out_fst_mem)
  unfold editCost
  rw [← Finset.sum_union hpair]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset
    (Finset.sym2_mono Finset.subset_union_left) (Finset.sym2_mono Finset.subset_union_right))
    (fun _ _ _ => bot_le)

/-- On a finite block of genes all from the same species, a relation graph (no same-species
 edges on that block) has MinWES cost zero for any extended nonnegative pair weights. The block
 need not have size at most two.

Sources: Derived here from the definition of a relation graph and MinWES in Dondi, Lafond and
 El-Mabrouk (2017), “Relation graphs” and “Problem statements”, doi:10.1186/s13015-017-0096-x. -/
theorem minWES_eq_zero_of_one_species {V S : Type*} (species : V → S) (R : SimpleGraph V)
    (w : Sym2 V → ℝ≥0∞) (Z : Finset V) (hs : ∀ x ∈ Z, ∀ y ∈ Z, species x = species y)
    (hr : ∀ x ∈ Z, ∀ y ∈ Z, R.Adj x y → species x ≠ species y) : minWES species R w Z = 0 := by
  classical
  refine le_antisymm ?_ bot_le
  refine iInf_le_of_le R (iInf_le_of_le ⟨?_, hr⟩ ?_)
  · rintro ⟨f⟩
    have h : (SimpleGraph.pathGraph 4).Adj 0 1 := by decide
    exact hr _ (f 0).property _ (f 1).property (f.map_rel_iff.mpr h)
      (hs _ (f 0).property _ (f 1).property)
  · simp [editCost]

/-- A rooted binary gene tree `T`, with its leaves in bijection `gene` with the vertices of a
 simple graph `H`, displays `H` with speciation nodes `spec` if all such nodes are internal and,
 for distinct genes, adjacency is exactly having a lowest common ancestor in `spec`. The other
 internal nodes represent duplications. The ancestor order includes equality.

Sources: Dondi, Lafond and El-Mabrouk (2017), “Trees” and “Relation graphs”,
 doi:10.1186/s13015-017-0096-x. -/
def DisplaysOrthology {V N : Type*} [Fintype N] (H : SimpleGraph V) (T : RootedBinTree N)
    (gene : V ≃ {v // T.IsLeaf v}) (spec : Set N) : Prop :=
  (∀ u ∈ spec, ¬ T.IsLeaf u) ∧ ∀ x y, H.Adj x y ↔ x ≠ y ∧
    ∃ u ∈ spec, T.Le (gene x) u ∧ T.Le (gene y) u ∧
      ∀ v, T.Le (gene x) v → T.Le (gene y) v → T.Le u v

/-- A relation graph `H` is consistent with a finite rooted binary species tree `T` and an
 assignment `species` of genes to species leaves when some finite event-labelled rooted binary
 gene tree displays `H` and is consistent at every speciation. Its LCA reconciliation maps each
 gene leaf to its assigned species leaf, and the images of the two children of every speciation
 node are incomparable in the inclusive species-tree ancestor order.

Sources: Dondi, Lafond and El-Mabrouk (2017), Definitions 1–2, doi:10.1186/s13015-017-0096-x. -/
def ConsistentWithSpecies {V S : Type*} [Fintype S] (T : RootedBinTree S)
    (species : V → {v // T.IsLeaf v}) (H : SimpleGraph V) : Prop :=
  ∃ n : ℕ, ∃ G : RootedBinTree (Fin n), ∃ gene : V ≃ {v // G.IsLeaf v}, ∃ spec : Set (Fin n),
    DisplaysOrthology H G gene spec ∧ ∃ lab M : Fin n → S,
      (∀ x, lab (gene x) = species x) ∧ IsLCAReconciliation G T lab M ∧
      ∀ u ∈ spec, ∀ a ∈ G.children u, ∀ b ∈ G.children u, a ≠ b → ¬ T.Le (M a) (M b)

/-- Given a finite gene family, a rooted binary species tree, an assignment of genes to its
 leaves, a relation graph `R` and unordered-pair weights `w`, the MinWEC value is the infimum
 of edit costs to graphs displayed by a species-consistent gene tree. On biological inputs,
 same-species pairs are nonedges of infinite weight. The formula also allows arbitrary extended
 nonnegative weights. For an empty gene family no rooted binary gene tree has the required leaf
 set, so the infimum is over no feasible graphs and equals infinity, not zero.

Sources: Dondi, Lafond and El-Mabrouk (2017), “Minimum weighted editing for consistency”,
 doi:10.1186/s13015-017-0096-x. -/
noncomputable def minWEC {V S : Type*} [Fintype V] [Fintype S] (T : RootedBinTree S)
    (species : V → {v // T.IsLeaf v}) (R : SimpleGraph V) (w : Sym2 V → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ H : SimpleGraph V, ⨅ (_ : ConsistentWithSpecies T species H), editCost R H w Finset.univ

/-- If a finite nonempty gene family has a rooted binary gene tree with exactly those leaves,
 all its genes come from one leaf `s` of the finite rooted binary species tree `T`, and the
 relation graph has no same-species edges, then its MinWEC optimum is zero, for arbitrary
 extended nonnegative pair weights. Labelling every internal gene-tree node as a duplication
 realizes the unchanged input; no speciation cut of the restricted species tree is needed.

Sources: Derived here from Definitions 1–2 and the MinWEC objective in Dondi, Lafond and
 El-Mabrouk (2017), doi:10.1186/s13015-017-0096-x. -/
theorem minWEC_eq_zero_of_one_species {V S : Type*} [Fintype V] [Fintype S] {n : ℕ}
    (T : RootedBinTree S) (s : {v // T.IsLeaf v}) (G : RootedBinTree (Fin n))
    (gene : V ≃ {v // G.IsLeaf v}) (R : SimpleGraph V) (w : Sym2 V → ℝ≥0∞)
    (hr : ∀ x y, ¬ R.Adj x y) : minWEC T (fun _ => s) R w = 0 := by
  have h : ConsistentWithSpecies T (fun _ => s) R := by
    refine ⟨n, G, gene, ∅, ?_, fun _ => s.val, fun _ => s.val, fun _ => rfl, ?_, ?_⟩
    · simp [DisplaysOrthology, hr]
    · refine ⟨fun _ _ => rfl, fun u hu => ⟨fun _ _ => ⟨0, rfl⟩, fun v hv => ?_⟩⟩
      obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr (show G.children u ≠ ∅ from hu)
      exact hv c hc
    · simp
  refine le_antisymm (iInf_le_of_le R (iInf_le_of_le h ?_)) bot_le
  simp [editCost]

end OrthologyEditing
