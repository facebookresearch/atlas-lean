/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import MathlibExt.GameTheory.ShapleyValueFormula
import Mathlib.Algebra.BigOperators.Pi

/-! # The rooted phylogenetic Shapley value equals Fair Proportion

For a finite rooted phylogenetic tree with nonnegative real edge lengths, the
original Shapley value of the rooted phylogenetic-diversity game at every taxon
equals its Fair Proportion index (`shapleyValue_eq_fairProportion`).

The proof decomposes the diversity game into per-edge games (one per tree edge,
paying the edge length exactly when the coalition holds a taxon below the edge),
splits the value by linearity of `shapleyFormula`, and evaluates each per-edge
game from the three Shapley axioms: taxa outside the edge's descendant taxa are
null players, taxa inside them are symmetric, and efficiency fixes the common
payoff to the edge length divided by the descendant count. The rooted-tree and
nonnegativity hypotheses are part of the pinned interface; the formal identity
uses only linearity and the three axioms.

## References

Sources: M. Fuchs and E. Y. Jin, "Equality of Shapley value and fair proportion
index in phylogenetic trees", Journal of Mathematical Biology 71 (2015),
1133–1147; K. Wicke and M. Fischer, "Comparing the rankings obtained from two
biodiversity indices: the Fair Proportion Index and the Shapley Value", Journal
of Theoretical Biology 430 (2017), 207–214,
https://doi.org/10.1016/j.jtbi.2017.07.010; Definitions 2–3 and Theorem 1 of
https://arxiv.org/abs/1507.08620v4.
-/

@[expose] public section

namespace WantedExt.Biology.PhylogeneticShapleyWanted

open MathlibExt.GameTheory.ShapleyValue

/-- Taxa below a vertex, including a taxon labelling the vertex itself. -/
noncomputable def descendantTaxa {V X : Type*} [Fintype X]
    (G : Digraph V) (label : X → V) (v : V) : Finset X := by
  classical
  exact Finset.univ.filter (fun a => Relation.ReflTransGen G.Adj v (label a))

open scoped BigOperators in
/-- **Rooted phylogenetic diversity of a labelled digraph.** The sum of `length u w`
over the edges `u → w` of `G` whose child endpoint `w` has some taxon of `S` among
its descendant taxa. -/
noncomputable def rootedPD {V X : Type*} [Fintype V] [Fintype X]
    (G : Digraph V) (label : X → V) (length : V → V → ℝ) (S : Set X) : ℝ := by
  classical
  exact ∑ e ∈ (Finset.univ : Finset (V × V)).filter
    (fun e => G.Adj e.1 e.2 ∧ ∃ a ∈ S, a ∈ descendantTaxa G label e.2),
    length e.1 e.2

/-- The normalized cooperative game with rooted phylogenetic diversity as its worth. -/
noncomputable def rootedPDGame {V X : Type*} [Fintype V] [Fintype X]
    (G : Digraph V) (label : X → V) (length : V → V → ℝ) : CoopGame X where
  charFun := rootedPD G label length
  empty := by classical simp [rootedPD]

open scoped BigOperators in
/-- Fair Proportion: each edge on the root-to-taxon path contributes its length
divided by the number of descendant leaves of its child endpoint. -/
noncomputable def fairProportion {V X : Type*} [Fintype V] [Fintype X]
    (G : Digraph V) (label : X → V) (length : V → V → ℝ) (a : X) : ℝ := by
  classical
  exact ∑ e ∈ (Finset.univ : Finset (V × V)).filter
    (fun e => G.Adj e.1 e.2 ∧ a ∈ descendantTaxa G label e.2),
    length e.1 e.2 / ((descendantTaxa G label e.2).card : ℝ)

/-- The per-edge game: worth `length e.1 e.2` when the coalition holds some taxon
below the child endpoint `e.2`, and `0` otherwise. -/
private noncomputable def edgeGame {V X : Type*} [Fintype X]
    (G : Digraph V) (label : X → V) (length : V → V → ℝ) (e : V × V) :
    CoopGame X where
  charFun := by
    classical
    exact fun S => if (∃ a ∈ S, a ∈ descendantTaxa G label e.2)
      then length e.1 e.2 else 0
  empty := by simp

/-- A taxon outside an edge's descendant taxa is a null player of the per-edge game. -/
private theorem isNullPlayer_edgeGame_of_not_mem {V X : Type*} [Fintype X]
    [DecidableEq X] (G : Digraph V) (label : X → V) (length : V → V → ℝ)
    (e : V × V) {a : X} (ha : a ∉ descendantTaxa G label e.2) :
    IsNullPlayer (edgeGame G label length e) a := by
  intro S _
  simp only [edgeGame]
  have hiff : (∃ b ∈ insert a S, b ∈ descendantTaxa G label e.2) ↔
      (∃ b ∈ S, b ∈ descendantTaxa G label e.2) := by
    rw [Set.exists_mem_insert]
    simp [ha]
  by_cases hC : ∃ b ∈ S, b ∈ descendantTaxa G label e.2
  · rw [ite_eq_left (hiff.mpr hC), ite_eq_left hC]
  · rw [ite_eq_right (fun h => hC (hiff.mp h)), ite_eq_right hC]

/-- Swapping two taxa below an edge fixes the per-edge game. -/
private theorem edgeGame_swap_invariant {V X : Type*} [Fintype X] [DecidableEq X]
    (G : Digraph V) (label : X → V) (length : V → V → ℝ) (e : V × V)
    {a b : X} (ha : a ∈ descendantTaxa G label e.2)
    (hb : b ∈ descendantTaxa G label e.2) (S : Set X) :
    (edgeGame G label length e).charFun ((Equiv.swap a b) '' S) =
      (edgeGame G label length e).charFun S := by
  have hmem : ∀ d : X, (Equiv.swap a b) d ∈ descendantTaxa G label e.2 ↔
      d ∈ descendantTaxa G label e.2 := by
    intro d
    by_cases hda : d = a
    · subst hda
      simp [Equiv.swap_apply_left, ha, hb]
    · by_cases hdb : d = b
      · subst hdb
        simp [Equiv.swap_apply_right, ha, hb]
      · rw [Equiv.swap_apply_of_ne_of_ne hda hdb]
  have hiff : (∃ c ∈ (Equiv.swap a b) '' S, c ∈ descendantTaxa G label e.2) ↔
      (∃ c ∈ S, c ∈ descendantTaxa G label e.2) := by
    rw [Set.exists_mem_image]
    exact exists_congr fun d => and_congr Iff.rfl (hmem d)
  simp only [edgeGame]
  by_cases hC : ∃ c ∈ S, c ∈ descendantTaxa G label e.2
  · rw [ite_eq_left (hiff.mpr hC), ite_eq_left hC]
  · rw [ite_eq_right (fun h => hC (hiff.mp h)), ite_eq_right hC]

/-- Two taxa below an edge receive equal per-edge Shapley payoffs. -/
private theorem shapleyFormula_edgeGame_eq_of_both_mem {V X : Type*} [Fintype X]
    [DecidableEq X] (G : Digraph V) (label : X → V) (length : V → V → ℝ)
    (e : V × V) {a b : X} (ha : a ∈ descendantTaxa G label e.2)
    (hb : b ∈ descendantTaxa G label e.2) :
    shapleyFormula (edgeGame G label length e) a =
      shapleyFormula (edgeGame G label length e) b := by
  have hinv : ∀ S : Set X, (edgeGame G label length e).charFun
      ((Equiv.swap a b) '' S) = (edgeGame G label length e).charFun S :=
    fun S => edgeGame_swap_invariant G label length e ha hb S
  have h := shapleyFormula_isSymmetric (Equiv.swap a b)
    (edgeGame G label length e) hinv a
  rw [Equiv.swap_apply_left] at h
  exact h.symm

open scoped BigOperators in
/-- A taxon below an edge receives the edge length divided by the descendant
count as its per-edge Shapley payoff. -/
private theorem shapleyFormula_edgeGame_of_mem {V X : Type*} [Fintype X]
    [DecidableEq X] (G : Digraph V) (label : X → V) (length : V → V → ℝ)
    (e : V × V) {a : X} (ha : a ∈ descendantTaxa G label e.2) :
    shapleyFormula (edgeGame G label length e) a =
      length e.1 e.2 / ((descendantTaxa G label e.2).card : ℝ) := by
  have heff := shapleyFormula_isEfficient (edgeGame G label length e)
  have hchar : (edgeGame G label length e).charFun Set.univ = length e.1 e.2 := by
    simp only [edgeGame]
    rw [ite_eq_left ⟨a, Set.mem_univ a, ha⟩]
  rw [hchar] at heff
  have hnull : ∀ i : X, i ∉ descendantTaxa G label e.2 →
      shapleyFormula (edgeGame G label length e) i = 0 := fun i hi =>
    shapleyFormula_satisfiesNullPlayerAxiom _ i
      (isNullPlayer_edgeGame_of_not_mem G label length e hi)
  have hsum : ∑ i : X, shapleyFormula (edgeGame G label length e) i =
      ((descendantTaxa G label e.2).card : ℝ) *
        shapleyFormula (edgeGame G label length e) a := by
    have hsub := Finset.sum_subset (Finset.subset_univ (descendantTaxa G label e.2))
      (fun i _ hi => hnull i hi)
    rw [← hsub]
    rw [Finset.sum_congr rfl
      (fun i hi => shapleyFormula_edgeGame_eq_of_both_mem G label length e hi ha)]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum] at heff
  have hcard : ((descendantTaxa G label e.2).card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr ⟨a, ha⟩
  rw [eq_div_iff_mul_eq hcard, mul_comm]
  exact heff

open scoped BigOperators in
/-- The diversity game is the sum of the per-edge games over all edges. -/
private theorem rootedPDGame_eq_sum_edgeGame {V X : Type*} [Fintype V] [Fintype X]
    [DecidableEq X] (G : Digraph V) [DecidableRel G.Adj] (label : X → V)
    (length : V → V → ℝ) :
    rootedPDGame G label length =
      ∑ e ∈ (Finset.univ : Finset (V × V)).filter (fun e => G.Adj e.1 e.2),
        edgeGame G label length e := by
  classical
  ext S
  rw [charFun_sum]
  simp only [rootedPDGame, rootedPD, edgeGame]
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hAdj : G.Adj e.1 e.2 <;>
    by_cases hQ : ∃ a ∈ S, a ∈ descendantTaxa G label e.2 <;> simp [hAdj, hQ]

open scoped BigOperators in
/-- For every taxon of a finite rooted phylogenetic tree with nonnegative real edge
lengths, the original Shapley value of the rooted phylogenetic-diversity game equals
its Fair Proportion index. `label` bijectively labels all leaves (the sinks of the
root-oriented tree); `hT` gives a unique root-to-vertex path. Arbitrary branching is
allowed, including unary vertices and the one-vertex tree. Thus no binary restriction
is imposed. A contributing edge has at least the taxon `a` below it, so its descendant
count is positive. Wicke and Fischer take all edge lengths positive (their Section 2);
zero lengths are allowed here.

Here `n = Fintype.card X`. The imported `shapleyFormula` sums over all coalitions
`S` containing `a`, including singletons, with coefficient
`(|S| - 1)! * (n - |S|)! / n!` and marginal contribution
`rootedPD S - rootedPD (S.erase a)`. The root is included in every connecting subtree,
and the empty coalition has diversity zero.

Sources: M. Fuchs and E. Y. Jin, "Equality of Shapley value and fair proportion index
in phylogenetic trees", Journal of Mathematical Biology 71 (2015), 1133–1147;
K. Wicke and M. Fischer, "Comparing the rankings obtained from two biodiversity
indices: the Fair Proportion Index and the Shapley Value", Journal of Theoretical
Biology 430 (2017), 207–214, https://doi.org/10.1016/j.jtbi.2017.07.010;
Definitions 2–3 and Theorem 1 of https://arxiv.org/abs/1507.08620v4. -/
public theorem shapleyValue_eq_fairProportion
    (V X : Type*) [Fintype V] [Fintype X] [DecidableEq X]
    (G : Digraph V) [DecidableRel G.Adj] (root : V)
    (hT : G.IsRootedTree root) (label : X ≃ ↥G.leaves)
    (length : V → V → ℝ) (hLength : ∀ u v, G.Adj u v → 0 ≤ length u v) :
    ∀ a : X,
      shapleyFormula (rootedPDGame G (fun x => (label x).val) length) a =
        fairProportion G (fun x => (label x).val) length a
    := by
  classical
  -- The interface hypotheses `hT` and `hLength` are not needed below.
  have _ := hT
  have _ := hLength
  intro a
  rw [rootedPDGame_eq_sum_edgeGame, map_sum, Finset.sum_apply]
  have hpos : ∀ e ∈ ((Finset.univ : Finset (V × V)).filter
      (fun e => G.Adj e.1 e.2)).filter
      (fun e => a ∈ descendantTaxa G (fun x => (label x).val) e.2),
      shapleyFormula (edgeGame G (fun x => (label x).val) length e) a =
        length e.1 e.2 /
          ((descendantTaxa G (fun x => (label x).val) e.2).card : ℝ) := by
    intro e he
    rw [Finset.mem_filter] at he
    exact shapleyFormula_edgeGame_of_mem G _ length e he.2
  have hneg : ∀ e ∈ ((Finset.univ : Finset (V × V)).filter
      (fun e => G.Adj e.1 e.2)).filter
      (fun e => ¬ a ∈ descendantTaxa G (fun x => (label x).val) e.2),
      shapleyFormula (edgeGame G (fun x => (label x).val) length e) a = 0 := by
    intro e he
    rw [Finset.mem_filter] at he
    exact shapleyFormula_satisfiesNullPlayerAxiom _ a
      (isNullPlayer_edgeGame_of_not_mem G _ length e he.2)
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset (V × V)).filter (fun e => G.Adj e.1 e.2))
    (fun e => a ∈ descendantTaxa G (fun x => (label x).val) e.2)
    (fun e => shapleyFormula (edgeGame G (fun x => (label x).val) length e) a)
  rw [Finset.sum_congr rfl hpos, Finset.sum_eq_zero hneg, add_zero] at hsplit
  rw [← hsplit]
  simp only [fairProportion]
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hAdj : G.Adj e.1 e.2 <;>
    by_cases hp : a ∈ descendantTaxa G (fun x => (label x).val) e.2 <;>
      simp [hAdj, hp]

end WantedExt.Biology.PhylogeneticShapleyWanted
