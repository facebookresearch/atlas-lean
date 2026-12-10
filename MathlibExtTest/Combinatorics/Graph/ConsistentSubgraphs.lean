/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Graph.ConsistentSubgraphs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases

/-! # Finite checks for counting consistent subgraphs -/

namespace ConsistentSubgraphsTest

open Digraph Finset Relation

private theorem empty_count : cdag (⊥ : Digraph (Fin 0)) = 1 := by simp [cdag_discrete]

private theorem singleton_count : cdag (⊥ : Digraph (Fin 1)) = 2 := by simp [cdag_discrete]

private theorem discrete_three : cdag (⊥ : Digraph (Fin 3)) = 8 := by simp [cdag_discrete]

-- The ambient graph is infinite; only the two retained vertices are enumerated.
private theorem infinite_carrier :
    cdagOn (⟨fun a b : ℕ ↦ a = 100 ∧ b = 101⟩ : Digraph ℕ) {100, 101} = 3 := by
  rw [cdagOn_eq_filter]
  decide

private theorem chain_four : cdag (chain 4) = 5 := cdag_chain 4

private abbrev diamond : Digraph (Fin 4) :=
  ⟨fun a b ↦ (a, b) ∈ ({(0, 1), (0, 2), (1, 3), (2, 3)} : Finset (Fin 4 × Fin 4))⟩

private theorem diamond_count : cdag diamond = 6 := by rw [cdag_eq_filter]; decide

private theorem diamond_parents : diamond.parentsOf 3 = {1, 2} := by
  ext i
  fin_cases i <;> simp [parentsOf]

private theorem diamond_anc : extendedAncestors diamond 3 = univ := by
  apply eq_univ_of_forall
  intro i
  apply mem_extendedAncestors.mpr
  fin_cases i
  · exact (ReflTransGen.single (by decide : diamond.Adj 0 1)).tail (by decide)
  · exact .single (by decide)
  · exact .single (by decide)
  · exact .refl

private theorem leaf_desc {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) (v : V)
    (hv : ∀ w, ¬ G.Adj v w) : extendedDescendants G v = {v} := by
  ext x
  simp only [mem_extendedDescendants, mem_singleton]
  constructor
  · intro p
    rcases p.cases_head with h | ⟨w, e, _⟩
    · exact h.symm
    · exact (hv w e).elim
  · rintro rfl
    exact .refl

private theorem diamond_desc : extendedDescendants diamond 3 = {3} := leaf_desc _ _ (by decide)

-- The two sides are checked independently: the five ideals omitting the sink and the one
-- ideal that contains it and hence all four vertices.
private theorem diamond_pivot :
    cdagOn diamond (extendedDescendants diamond 3)ᶜ = 5 ∧
    cdagOn diamond (extendedAncestors diamond 3)ᶜ = 1 ∧ cdag diamond = 5 + 1 := by
  have h₅ : cdagOn diamond ({3} : Finset (Fin 4))ᶜ = 5 := by rw [cdagOn_eq_filter]; decide
  have split := cdag_pivot diamond 3
  rw [diamond_desc, diamond_anc, compl_univ, cdagOn_empty, h₅] at split ⊢
  exact ⟨rfl, rfl, split⟩

private theorem diamond_dual : cdag (reverse diamond) = 6 :=
  (cdag_reverse diamond).symm.trans diamond_count

private abbrev fork : Digraph (Fin 3) :=
  ⟨fun a b ↦ (a, b) ∈ ({(0, 1), (0, 2)} : Finset (Fin 3 × Fin 3))⟩

private theorem ranked_acyclic {n : ℕ} {G : Digraph (Fin n)}
    (h : ∀ a b, G.Adj a b → a.val < b.val) : G.IsAcyclic :=
  isAcyclic_iff_wellFounded.mpr ((measure Fin.val).wf.mono h)

private theorem fork_tree :
    subtreeCount fork 0 = 1 + ∏ w ∈ fork.childrenOf 0, subtreeCount fork w :=
  subtreeCount_eq_one_add_prod fork (ranked_acyclic (by decide))
    (by unfold Relator.LeftUnique; decide) 0

private theorem fork_rooted : fork.IsRootedTree 0 := by
  refine ⟨ranked_acyclic (by decide), by decide, ?_, ?_⟩
  · intro v hv
    refine ⟨0, ?_, ?_⟩
    · fin_cases v <;> first | decide | exact (hv rfl).elim
    · intro p e
      exact (by decide : ∀ a b, fork.Adj a b → a = 0) p v e
  · intro v
    fin_cases v
    · exact .refl
    · exact .single (by decide)
    · exact .single (by decide)

private theorem fork_root_product : cdag fork = 1 + ∏ w ∈ fork.childrenOf 0, subtreeCount fork w :=
  cdag_of_isRootedTree fork fork_rooted

private theorem fork_values : subtreeCount fork 0 = 5 ∧ subtreeCount fork 1 = 2 ∧
    subtreeCount fork 2 = 2 := by
  have h : extendedDescendants fork 0 = univ := by
    apply eq_univ_of_forall
    intro x
    apply mem_extendedDescendants.mpr
    fin_cases x
    · exact .refl
    · exact .single (by decide)
    · exact .single (by decide)
  have h₁ := leaf_desc fork 1 (by decide)
  have h₂ := leaf_desc fork 2 (by decide)
  unfold subtreeCount
  rw [h, h₁, h₂, cdagOn_eq_filter, cdagOn_eq_filter, cdagOn_eq_filter]
  decide

private theorem fork_children : fork.childrenOf 0 = {1, 2} := by decide

private theorem fork_product_values : (5 : ℕ) = 1 + 2 * 2 := by
  have h := fork_tree
  rw [fork_children, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    fork_values.1, fork_values.2.1, fork_values.2.2] at h

private abbrev forest : Digraph (Fin 4) :=
  ⟨fun a b ↦ (a, b) ∈ ({(0, 1), (2, 3)} : Finset (Fin 4 × Fin 4))⟩

private theorem forest_roots : forest.roots = {0, 2} := by
  ext x
  simp only [roots, mem_filter, mem_univ, true_and]
  revert x
  decide

private theorem two_tree_forest : cdag forest = subtreeCount forest 0 * subtreeCount forest 2 := by
  rw [cdag_forest forest (ranked_acyclic (by decide))
    (by unfold Relator.LeftUnique; decide), forest_roots]
  simp

private theorem two_tree_count : cdag forest = 9 := by rw [cdag_eq_filter]; decide

-- A seven-vertex, seven-edge DAG with the numerical profile of Figure 2; the edge list is
-- specified here rather than attributed to the illustration.
private abbrev sevenEdges : Finset (Fin 7 × Fin 7) :=
  {(0, 1), (0, 2), (0, 4), (1, 3), (2, 3), (3, 5), (5, 6)}

private abbrev seven : Digraph (Fin 7) := ⟨fun a b ↦ (a, b) ∈ sevenEdges⟩

private theorem seven_profile : Fintype.card (Fin 7) = 7 ∧ sevenEdges.card = 7 ∧ seven.IsAcyclic :=
  ⟨by decide, by decide, ranked_acyclic (by decide)⟩

private theorem seven_count : cdag seven = 15 := by rw [cdag_eq_filter]; decide

-- Vertex 3 separates the chain 5 → 6 from the stem. Omitting it gives nine choices;
-- including it gives three choices on the chain and two choices on the remaining stem.
private theorem seven_branch :
    cdag seven = cdagOn seven {0, 1, 2, 4} + cdagOn seven {5, 6} * cdagOn seven {4} := by
  let D : Finset (Fin 7) := {3, 5, 6}
  let A : Finset (Fin 7) := {0, 1, 2, 3}
  have desc : extendedDescendants seven 3 = D := by
    ext x
    rw [mem_extendedDescendants]
    constructor
    · intro p
      have step : ∀ a ∈ D, ∀ b, seven.Adj a b → b ∈ D := by decide
      induction p with
      | refl => decide
      | tail _ e ih => exact step _ ih _ e
    · intro hx
      simp only [D, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact .refl
      · exact .single (by decide)
      · exact (ReflTransGen.single (by decide : seven.Adj 3 5)).tail (by decide)
  have anc : extendedAncestors seven 3 = A := by
    ext x
    rw [mem_extendedAncestors]
    constructor
    · intro p
      have step : IsConsistent seven A := by unfold IsConsistent; decide
      exact p.head_induction_on (by decide : (3 : Fin 7) ∈ A) fun e _ ih ↦ step _ ih _ e
    · intro hx
      simp only [A, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (ReflTransGen.single (by decide : seven.Adj 0 1)).tail (by decide)
      · exact .single (by decide)
      · exact .single (by decide)
      · exact .refl
  have h := cdag_branching seven seven_profile.2.2 3 (by rw [desc]; decide)
  rw [desc, anc] at h
  have hd : Dᶜ = {0, 1, 2, 4} := by decide
  have hb : D.erase 3 = {5, 6} := by decide
  have hs : (D.erase 3)ᶜ \ A = {4} := by decide
  rwa [hd, hs, hb] at h

private theorem seven_branch_sizes : cdagOn seven {0, 1, 2, 4} = 9 ∧
    cdagOn seven {5, 6} = 3 ∧ cdagOn seven {4} = 2 := by
  rw [cdagOn_eq_filter, cdagOn_eq_filter, cdagOn_eq_filter]
  decide

end ConsistentSubgraphsTest
