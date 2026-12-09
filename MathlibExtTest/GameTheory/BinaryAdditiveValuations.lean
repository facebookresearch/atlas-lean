/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BinaryAdditiveValuations
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-!
# Tests for binary additive valuations

On two agents and three goods with a checkerboard 0/1 valuation, `T1` checks the binary
hypothesis and derives nonnegativity, bundle values on a mixed bundle and the bundle of all
desired goods, an allocation value on a mixed bundle, and present and absent incidence-graph
edges from `binaryAdditiveValuations_iff`. `T2` applies the converse direction to a
right-hand side built directly for the checkerboard profile: its nonnegativity and counting
conjuncts are proved from the definitions, and its incidence graph is built with
`SimpleGraph.fromRel` and shown to be the only one meeting the specification. `T2` also
checks, through the forward direction, that the constant-two profile, which violates the
incidence-graph conjunct, is not binary, and that any two graphs meeting the incidence
specification coincide.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExtTest.GameTheory.BinaryAdditiveValuations

open MathlibExt.GameTheory.FairDivision.Indivisible

/-- Checkerboard test valuation: `1` on even index sums, `0` otherwise. -/
def testVal : Fin 2 → Fin 3 → ℝ :=
  fun i g => if (i.val + g.val) % 2 = 0 then 1 else 0

/-- A test singleton value is one exactly on even index sums. -/
private theorem testVal_eq_one_iff (i : Fin 2) (g : Fin 3) :
    testVal i g = 1 ↔ (i.val + g.val) % 2 = 0 := by
  simp only [testVal]
  by_cases h : (i.val + g.val) % 2 = 0 <;> simp [h]

/-- `T1`: the test valuation is binary. -/
theorem test_isBinary : IsBinary testVal := by
  intro i g
  by_cases h : (i.val + g.val) % 2 = 0 <;> simp [testVal, h]

/-- `T1`: nonnegativity follows from the characterization. -/
theorem test_nonneg : ∀ i g, 0 ≤ testVal i g :=
  ((binaryAdditiveValuations_iff testVal).mp test_isBinary).1

/-- `T1`: desired goods of agent `0` inside `{0, 1}` are exactly `{0}`. -/
private theorem test_inter_01_0 :
    ({0, 1} : Finset (Fin 3)) ∩ desiredGoods testVal 0 = {0} := by
  ext g
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, desiredGoods,
    Finset.mem_filter, Finset.mem_univ, true_and, testVal_eq_one_iff]
  fin_cases g <;> decide

/-- `T1`: desired goods of agent `0` inside `{0, 2}` are exactly `{0, 2}`. -/
private theorem test_inter_02_0 :
    ({0, 2} : Finset (Fin 3)) ∩ desiredGoods testVal 0 = {0, 2} := by
  ext g
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, desiredGoods,
    Finset.mem_filter, Finset.mem_univ, true_and, testVal_eq_one_iff]
  fin_cases g <;> decide

/-- `T1`: a mixed bundle counts one desired good. -/
theorem test_bundleValue_mixed : bundleValue testVal 0 {0, 1} = 1 := by
  have hbundle := ((binaryAdditiveValuations_iff testVal).mp test_isBinary).2.1
  have e := hbundle 0 {0, 1}
  rw [test_inter_01_0] at e
  have hc : ({0} : Finset (Fin 3)).card = 1 := by decide
  rw [hc] at e
  simpa using e

/-- `T1`: the bundle of all desired goods counts two. -/
theorem test_bundleValue_desired : bundleValue testVal 0 {0, 2} = 2 := by
  have hbundle := ((binaryAdditiveValuations_iff testVal).mp test_isBinary).2.1
  have e := hbundle 0 {0, 2}
  rw [test_inter_02_0] at e
  have hc : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  rw [hc] at e
  simpa using e

/-- Test allocation: good `0` to agent `0`, the rest to agent `1`. -/
def testAlloc : Fin 3 → Fin 2 := fun g => if g = 0 then 0 else 1

/-- `T1`: agent `1` receives `{1, 2}` under the test allocation. -/
private theorem test_bundle_1 : bundle testAlloc 1 = {1, 2} := by decide

/-- `T1`: desired goods of agent `1` inside `{1, 2}` are exactly `{1}`. -/
private theorem test_inter_12_1 :
    ({1, 2} : Finset (Fin 3)) ∩ desiredGoods testVal 1 = {1} := by
  ext g
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, desiredGoods,
    Finset.mem_filter, Finset.mem_univ, true_and, testVal_eq_one_iff]
  fin_cases g <;> decide

/-- `T1`: the allocation value on a mixed bundle counts one desired good. -/
theorem test_value_mixed : value testVal testAlloc 1 = 1 := by
  have hval := ((binaryAdditiveValuations_iff testVal).mp test_isBinary).2.2.1
  have e := hval testAlloc 1
  rw [test_bundle_1, test_inter_12_1] at e
  have hc : ({1} : Finset (Fin 3)).card = 1 := by decide
  rw [hc] at e
  simpa using e

/-- `T1`: good `0` is desired by agent `0`. -/
private theorem test_mem_0 : (0 : Fin 3) ∈ desiredGoods testVal 0 := by
  simp only [desiredGoods, Finset.mem_filter, Finset.mem_univ, true_and,
    testVal_eq_one_iff]
  decide

/-- `T1`: good `1` is not desired by agent `0`. -/
private theorem test_not_mem_1 : (1 : Fin 3) ∉ desiredGoods testVal 0 := by
  simp only [desiredGoods, Finset.mem_filter, Finset.mem_univ, true_and,
    testVal_eq_one_iff]
  decide

/-- `T1`: the incidence graph has the expected present and absent edges. -/
theorem test_graph_edges :
    ∃ G : SimpleGraph (Fin 2 ⊕ Fin 3), G ≤ completeBipartiteGraph (Fin 2) (Fin 3)
      ∧ G.Adj (.inl 0) (.inr 0) ∧ ¬ G.Adj (.inl 0) (.inr 1) := by
  obtain ⟨G, ⟨hle, hspec⟩, -⟩ :=
    ((binaryAdditiveValuations_iff testVal).mp test_isBinary).2.2.2
  refine ⟨G, hle, (hspec 0 0).1.mpr test_mem_0, ?_⟩
  intro hc
  exact test_not_mem_1 ((hspec 0 1).1.mp hc)

/-- `T2`: the checkerboard values are nonnegative, checked from the definition. -/
private theorem test_nonneg_direct : ∀ i g, 0 ≤ testVal i g := by
  intro i g
  unfold testVal
  split_ifs <;> norm_num

/-- `T2`: each checkerboard value is the indicator of being one. -/
private theorem testVal_eq_ite (i : Fin 2) (g : Fin 3) :
    testVal i g = if testVal i g = 1 then 1 else 0 := by
  unfold testVal
  split_ifs <;> simp_all

/-- `T2`: checkerboard bundle values count desired goods, from the definitions. -/
private theorem test_bundleValue_count (i : Fin 2) (S : Finset (Fin 3)) :
    bundleValue testVal i S = ((S ∩ desiredGoods testVal i).card : ℝ) := by
  classical
  unfold bundleValue
  rw [Finset.sum_congr rfl fun g _ => testVal_eq_ite i g, Finset.sum_boole]
  congr 2
  ext g
  simp [desiredGoods]

/-- `T2`: the checkerboard incidence graph, built directly from its value-one pairs. -/
private def testGraph : SimpleGraph (Fin 2 ⊕ Fin 3) :=
  SimpleGraph.fromRel fun x y =>
    match x, y with
    | .inl i, .inr g => testVal i g = 1
    | _, _ => False

/-- `T2`: an agent and a good are adjacent in `testGraph` exactly at value one. -/
private theorem testGraph_adj (i : Fin 2) (g : Fin 3) :
    testGraph.Adj (.inl i) (.inr g) ↔ testVal i g = 1 := by
  simp [testGraph, SimpleGraph.fromRel_adj]

/-- `T2`: `testGraph` has no agent-agent edges. -/
private theorem testGraph_not_adj_inl (i j : Fin 2) :
    ¬ testGraph.Adj (.inl i) (.inl j) := by
  simp [testGraph, SimpleGraph.fromRel_adj]

/-- `T2`: `testGraph` has no good-good edges. -/
private theorem testGraph_not_adj_inr (g h : Fin 3) :
    ¬ testGraph.Adj (.inr g) (.inr h) := by
  simp [testGraph, SimpleGraph.fromRel_adj]

/-- `T2`: `testGraph` lies in the complete bipartite graph. -/
private theorem testGraph_le : testGraph ≤ completeBipartiteGraph (Fin 2) (Fin 3) := by
  rw [SimpleGraph.le_iff_adj]
  intro x y h
  cases x with
  | inl i =>
    cases y with
    | inl j => exact (testGraph_not_adj_inl i j h).elim
    | inr g => simp [completeBipartiteGraph_adj]
  | inr g =>
    cases y with
    | inl i => simp [completeBipartiteGraph_adj]
    | inr h' => exact (testGraph_not_adj_inr g h' h).elim

open Classical in
/-- `T2`: `testGraph` meets the incidence specification of the checkerboard profile. -/
private theorem testGraph_spec (i : Fin 2) (g : Fin 3) :
    (testGraph.Adj (.inl i) (.inr g) ↔ g ∈ desiredGoods testVal i) ∧
      testVal i g = if testGraph.Adj (.inl i) (.inr g) then 1 else 0 := by
  refine ⟨(testGraph_adj i g).trans (by simp [desiredGoods]), ?_⟩
  by_cases h : testVal i g = 1
  · have ha := (testGraph_adj i g).mpr h
    simp [ha, h]
  · have ha : ¬ testGraph.Adj (.inl i) (.inr g) := mt (testGraph_adj i g).mp h
    simp only [ha, ↓reduceIte]
    rw [testVal_eq_ite]
    simp [h]

open Classical in
/-- `T2`: every graph meeting the incidence specification is `testGraph`. -/
private theorem testGraph_unique (G : SimpleGraph (Fin 2 ⊕ Fin 3))
    (hG : G ≤ completeBipartiteGraph (Fin 2) (Fin 3) ∧ ∀ (i : Fin 2) (g : Fin 3),
      (G.Adj (.inl i) (.inr g) ↔ g ∈ desiredGoods testVal i) ∧
      testVal i g = if G.Adj (.inl i) (.inr g) then 1 else 0) :
    G = testGraph := by
  obtain ⟨hle, hspec⟩ := hG
  have hle' := SimpleGraph.le_iff_adj.mp hle
  ext x y
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      have hn : ¬ G.Adj (.inl i) (.inl j) := fun h => by
        simpa [completeBipartiteGraph_adj] using hle' _ _ h
      exact iff_of_false hn (testGraph_not_adj_inl i j)
    | inr g => exact (hspec i g).1.trans (testGraph_spec i g).1.symm
  | inr g =>
    cases y with
    | inl i =>
      rw [G.adj_comm, testGraph.adj_comm]
      exact (hspec i g).1.trans (testGraph_spec i g).1.symm
    | inr h' =>
      have hn : ¬ G.Adj (.inr g) (.inr h') := fun h => by
        simpa [completeBipartiteGraph_adj] using hle' _ _ h
      exact iff_of_false hn (testGraph_not_adj_inr g h')

/-- `T2`: the converse direction, applied to the right-hand side built directly for the
checkerboard profile, recovers that it is binary. -/
theorem test_isBinary_of_rhs : IsBinary testVal :=
  (binaryAdditiveValuations_iff testVal).mpr
    ⟨test_nonneg_direct, test_bundleValue_count,
      fun A i => test_bundleValue_count i (bundle A i),
      testGraph, ⟨testGraph_le, testGraph_spec⟩, testGraph_unique⟩

/-- Constant-two test profile: every singleton value is two. -/
def testValTwo : Fin 2 → Fin 3 → ℝ := fun _ _ => 2

/-- `T2`: the constant-two profile is not binary: it fails the incidence-graph conjunct. -/
theorem test_const_two_not_binary : ¬ IsBinary testValTwo := by
  apply (binaryAdditiveValuations_iff testValTwo).not.mpr
  rintro ⟨-, _, _, G, ⟨-, hspec⟩, -⟩
  have hvg := (hspec 0 0).2
  simp only [testValTwo] at hvg
  by_cases h : G.Adj (.inl 0) (.inr 0)
  · simp [h] at hvg
  · simp [h] at hvg

open Classical in
/-- `T2`: any two graphs meeting the incidence specification coincide. -/
theorem test_graph_unique (G₁ G₂ : SimpleGraph (Fin 2 ⊕ Fin 3))
    (h₁ : G₁ ≤ completeBipartiteGraph (Fin 2) (Fin 3) ∧ ∀ (i : Fin 2) (g : Fin 3),
      (G₁.Adj (.inl i) (.inr g) ↔ g ∈ desiredGoods testVal i) ∧
      testVal i g = if G₁.Adj (.inl i) (.inr g) then 1 else 0)
    (h₂ : G₂ ≤ completeBipartiteGraph (Fin 2) (Fin 3) ∧ ∀ (i : Fin 2) (g : Fin 3),
      (G₂.Adj (.inl i) (.inr g) ↔ g ∈ desiredGoods testVal i) ∧
      testVal i g = if G₂.Adj (.inl i) (.inr g) then 1 else 0) :
    G₁ = G₂ :=
  ExistsUnique.unique (((binaryAdditiveValuations_iff testVal).mp test_isBinary).2.2.2) h₁ h₂

end MathlibExtTest.GameTheory.BinaryAdditiveValuations

end
