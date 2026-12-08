/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BinaryAdditiveValuations
import Mathlib.Tactic.FinCases

/-!
# Tests for binary additive valuations

On two agents and three goods with a checkerboard 0/1 valuation, `T1` checks the binary
hypothesis and derives nonnegativity, bundle values on a mixed bundle and the bundle of all
desired goods, an allocation value on a mixed bundle, and present and absent incidence-graph
edges from `binaryAdditiveValuations_iff`. `T2` exercises the converse direction: the
constant-two profile fails the incidence-graph conjunct, so it is not binary, and any two
graphs meeting the incidence specification coincide.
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

/-- `T2`: the converse direction recovers binarity from the right-hand side. -/
theorem test_isBinary_of_rhs : IsBinary testVal :=
  (binaryAdditiveValuations_iff testVal).mpr
    ((binaryAdditiveValuations_iff testVal).mp test_isBinary)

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
