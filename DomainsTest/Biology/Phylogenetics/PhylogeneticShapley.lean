/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.PhylogeneticShapley
import Mathlib.Tactic.FinCases

/-! # Tests for the phylogenetic Shapley value

`shapleyValue_eq_fairProportion` checked on a five-edge tree with three taxa:
one shared edge with two taxa below it, single-taxon edges, a unary vertex and
a zero-length edge. The per-taxon values (`testShapley0`, `testShapley1`,
`testShapley2`) go through the theorem, and `sum_fairProportion` is the
efficiency corollary for an arbitrary instance.
-/

namespace DomainsTest.Biology.PhylogeneticShapley

open WantedExt.Biology.PhylogeneticShapleyWanted
open MathlibExt.GameTheory.ShapleyValue

/-- The test tree: edges `0 → 1`, `0 → 2`, `1 → 3`, `1 → 4`, `3 → 5`. -/
private def testDigraph : Digraph (Fin 6) where
  Adj u v := (u, v) ∈ [(0, 1), (0, 2), (1, 3), (1, 4), (3, 5)]

private instance : DecidableRel testDigraph.Adj := fun u v => by
  simp only [testDigraph]
  infer_instance

private theorem testAdj01 : testDigraph.Adj 0 1 := by decide
private theorem testAdj02 : testDigraph.Adj 0 2 := by decide
private theorem testAdj13 : testDigraph.Adj 1 3 := by decide
private theorem testAdj14 : testDigraph.Adj 1 4 := by decide
private theorem testAdj35 : testDigraph.Adj 3 5 := by decide

/-- Reachability in the test tree, as an explicit pair list. -/
private def testReachList : List (Fin 6 × Fin 6) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 1), (1, 3), (1, 4),
    (1, 5), (2, 2), (3, 3), (3, 5), (4, 4), (5, 5)]

private theorem testReach_mem : ∀ {u v : Fin 6},
    Relation.ReflTransGen testDigraph.Adj u v → (u, v) ∈ testReachList := by
  intro u v h
  induction h
  case refl => fin_cases u <;> decide
  case tail b c h1 h2 ih =>
    revert ih h2
    fin_cases u <;> fin_cases b <;> fin_cases c <;> decide

private theorem testReach_iff : ∀ u v : Fin 6,
    Relation.ReflTransGen testDigraph.Adj u v ↔ (u, v) ∈ testReachList := by
  intro u v
  constructor
  · intro h
    exact testReach_mem h
  · intro h
    simp only [testReachList, List.mem_cons, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      hnil := h
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single testAdj01
    · exact Relation.ReflTransGen.single testAdj02
    · exact (Relation.ReflTransGen.single testAdj01).tail testAdj13
    · exact (Relation.ReflTransGen.single testAdj01).tail testAdj14
    · exact ((Relation.ReflTransGen.single testAdj01).tail testAdj13).tail
        testAdj35
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single testAdj13
    · exact Relation.ReflTransGen.single testAdj14
    · exact (Relation.ReflTransGen.single testAdj13).tail testAdj35
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single testAdj35
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.refl
    · simp at hnil

private theorem testReach : ∀ v,
    Relation.ReflTransGen testDigraph.Adj 0 v := by
  intro v
  have hmem : (0, v) ∈ testReachList := by fin_cases v <;> decide
  exact (testReach_iff 0 v).mpr hmem

private theorem testParentsCard : ∀ v : Fin 6, v ≠ 0 →
    (Finset.univ.filter (fun u => testDigraph.Adj u v)).card = 1 := by decide

private theorem testUniqueParent : ∀ v : Fin 6, v ≠ 0 →
    ∃! u, testDigraph.Adj u v := by
  intro v hv
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (testParentsCard v hv)
  refine ⟨a, ?_, ?_⟩
  · have hm : a ∈ Finset.univ.filter (fun u => testDigraph.Adj u v) := by
      rw [ha]
      exact Finset.mem_singleton_self a
    simpa using hm
  · intro y hy
    have hm : y ∈ Finset.univ.filter (fun u => testDigraph.Adj u v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
    rw [ha] at hm
    simpa using hm

private theorem testIsTree : testDigraph.IsRootedTree 0 := by
  rw [Digraph.isRootedTree_iff]
  refine ⟨?_, ?_, ?_⟩
  · decide
  · exact testUniqueParent
  · exact testReach

private theorem testLeaves : testDigraph.leaves = {2, 4, 5} := by decide

/-- The leaf labelling `0 ↦ 2`, `1 ↦ 4`, `2 ↦ 5`. -/
private def testLabelFun : Fin 3 → ↥testDigraph.leaves
  | 0 => ⟨2, by decide⟩
  | 1 => ⟨4, by decide⟩
  | 2 => ⟨5, by decide⟩

private def testLabelInv : ↥testDigraph.leaves → Fin 3 := fun x =>
  if x.val = 2 then 0 else if x.val = 4 then 1 else 2

private def testLabel : Fin 3 ≃ ↥testDigraph.leaves where
  toFun := testLabelFun
  invFun := testLabelInv
  left_inv := by
    intro i
    fin_cases i <;> rfl
  right_inv := by
    intro x
    obtain ⟨v, hv⟩ := x
    rw [testLeaves, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at hv
    obtain rfl | rfl | rfl := hv <;> rfl

/-- Test lengths: `4`, `2`, `0`, `8`, `6` on the five edges, `0` elsewhere. -/
private def testLength : Fin 6 → Fin 6 → ℝ
  | 0, 1 => 4
  | 0, 2 => 2
  | 1, 3 => 0
  | 1, 4 => 8
  | 3, 5 => 6
  | _, _ => 0

private theorem testLength_nonneg : ∀ u v, testDigraph.Adj u v →
    0 ≤ testLength u v := by
  intro u v h
  simp only [testDigraph, List.mem_cons, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | hnil := h
  · norm_num [testLength]
  · norm_num [testLength]
  · norm_num [testLength]
  · norm_num [testLength]
  · norm_num [testLength]
  · simp at hnil

private theorem testD1 :
    descendantTaxa testDigraph (fun x => (testLabel x).val) 1 = {1, 2} := by
  ext a
  simp only [descendantTaxa, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  rw [testReach_iff]
  fin_cases a <;> decide

private theorem testD2 :
    descendantTaxa testDigraph (fun x => (testLabel x).val) 2 = {0} := by
  ext a
  simp only [descendantTaxa, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  rw [testReach_iff]
  fin_cases a <;> decide

private theorem testD3 :
    descendantTaxa testDigraph (fun x => (testLabel x).val) 3 = {2} := by
  ext a
  simp only [descendantTaxa, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  rw [testReach_iff]
  fin_cases a <;> decide

private theorem testD4 :
    descendantTaxa testDigraph (fun x => (testLabel x).val) 4 = {1} := by
  ext a
  simp only [descendantTaxa, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  rw [testReach_iff]
  fin_cases a <;> decide

private theorem testD5 :
    descendantTaxa testDigraph (fun x => (testLabel x).val) 5 = {2} := by
  ext a
  simp only [descendantTaxa, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  rw [testReach_iff]
  fin_cases a <;> decide

private theorem testCard12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide

private theorem testFP0 :
    fairProportion testDigraph (fun x => (testLabel x).val) testLength 0 =
      2 := by
  simp only [fairProportion]
  rw [Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.subset_univ {(0, 2)}) ?h0]
  · rw [Finset.sum_singleton]
    dsimp only
    rw [ite_eq_left ⟨testAdj02, by
      rw [testD2]
      exact Finset.mem_singleton_self 0⟩]
    rw [testD2]
    norm_num [testLength]
  · intro b _ hbE
    obtain ⟨b1, b2⟩ := b
    rw [ite_eq_right ?_]
    intro hcond
    obtain ⟨hAdj, hD⟩ := hcond
    simp only [descendantTaxa, Finset.mem_filter, Finset.mem_univ,
      true_and] at hD
    have hmem := testReach_mem hD
    fin_cases b1 <;> fin_cases b2 <;> revert hAdj hmem hbE <;> decide

private theorem testFP1 :
    fairProportion testDigraph (fun x => (testLabel x).val) testLength 1 =
      10 := by
  simp only [fairProportion]
  rw [Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.subset_univ {(0, 1), (1, 4)}) ?h0]
  · rw [Finset.sum_pair (by decide)]
    dsimp only
    rw [ite_eq_left ⟨testAdj01, by
      rw [testD1]
      decide⟩]
    rw [ite_eq_left ⟨testAdj14, by
      rw [testD4]
      exact Finset.mem_singleton_self 1⟩]
    rw [testD1, testD4, testCard12]
    norm_num [testLength]
  · intro b _ hbE
    obtain ⟨b1, b2⟩ := b
    rw [ite_eq_right ?_]
    intro hcond
    obtain ⟨hAdj, hD⟩ := hcond
    simp only [descendantTaxa, Finset.mem_filter, Finset.mem_univ,
      true_and] at hD
    have hmem := testReach_mem hD
    fin_cases b1 <;> fin_cases b2 <;> revert hAdj hmem hbE <;> decide

private theorem testFP2 :
    fairProportion testDigraph (fun x => (testLabel x).val) testLength 2 =
      8 := by
  simp only [fairProportion]
  rw [Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.subset_univ {(0, 1), (1, 3), (3, 5)}) ?h0]
  · rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    dsimp only
    rw [ite_eq_left ⟨testAdj01, by
      rw [testD1]
      decide⟩]
    rw [ite_eq_left ⟨testAdj13, by
      rw [testD3]
      exact Finset.mem_singleton_self 2⟩]
    rw [ite_eq_left ⟨testAdj35, by
      rw [testD5]
      exact Finset.mem_singleton_self 2⟩]
    rw [testD1, testD3, testD5, testCard12]
    norm_num [testLength]
  · intro b _ hbE
    obtain ⟨b1, b2⟩ := b
    rw [ite_eq_right ?_]
    intro hcond
    obtain ⟨hAdj, hD⟩ := hcond
    simp only [descendantTaxa, Finset.mem_filter, Finset.mem_univ,
      true_and] at hD
    have hmem := testReach_mem hD
    fin_cases b1 <;> fin_cases b2 <;> revert hAdj hmem hbE <;> decide

private theorem testMain : ∀ a : Fin 3,
    shapleyFormula
        (rootedPDGame testDigraph (fun x => (testLabel x).val) testLength)
        a =
      fairProportion testDigraph (fun x => (testLabel x).val) testLength a :=
  shapleyValue_eq_fairProportion (Fin 6) (Fin 3) testDigraph 0 testIsTree
    testLabel testLength testLength_nonneg

/-- Taxon `0` (leaf `2`): only the edge `0 → 2` contributes. -/
private theorem testShapley0 :
    shapleyFormula
        (rootedPDGame testDigraph (fun x => (testLabel x).val) testLength)
        0 =
      2 :=
  (testMain 0).trans testFP0

/-- Taxon `1` (leaf `4`): the shared edge splits its length in two. -/
private theorem testShapley1 :
    shapleyFormula
        (rootedPDGame testDigraph (fun x => (testLabel x).val) testLength)
        1 =
      10 :=
  (testMain 1).trans testFP1

/-- Taxon `2` (leaf `5`): shared, zero-length and unary edges all contribute. -/
private theorem testShapley2 :
    shapleyFormula
        (rootedPDGame testDigraph (fun x => (testLabel x).val) testLength)
        2 =
      8 :=
  (testMain 2).trans testFP2

open scoped BigOperators in
/-- Efficiency for Fair Proportion: the indices sum to the diversity of all taxa. -/
private theorem sum_fairProportion (V X : Type*) [Fintype V] [Fintype X]
    [DecidableEq X] (G : Digraph V) [DecidableRel G.Adj] (root : V)
    (hT : G.IsRootedTree root) (label : X ≃ ↥G.leaves)
    (length : V → V → ℝ) (hLength : ∀ u v, G.Adj u v → 0 ≤ length u v) :
    ∑ a, fairProportion G (fun x => (label x).val) length a =
      rootedPD G (fun x => (label x).val) length Set.univ := by
  have h := shapleyFormula_isEfficient
    (rootedPDGame G (fun x => (label x).val) length)
  simp_rw [shapleyValue_eq_fairProportion V X G root hT label length hLength]
    at h
  exact h

end DomainsTest.Biology.PhylogeneticShapley
