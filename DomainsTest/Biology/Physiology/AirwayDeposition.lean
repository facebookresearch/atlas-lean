/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.AirwayDeposition

/-! # Tests for the airway deposition Markov chain

A concrete three-segment airway tree: the root segment with two terminal daughters,
constant deposition probability `1 / 2` for each mechanism, and asymmetric daughter
flow fractions `1 / 4` and `3 / 4`. The tests exercise every transition case of
`WantedExt.Biology.AirwayDepositionWanted.exists_airwayDepositionChain`: bifurcation
rows, terminal rows, both absorbing rows, and zero entries for unspecified
transitions; the Markov-chain part is used through the one-step law of `ω 1`
via `IsFiniteMarkovChain.map_succ_eq_bind`.

## Main results

* `DomainsTest.Biology.AirwayDeposition.testDaughters`
* `DomainsTest.Biology.AirwayDeposition.testFlow`
* `DomainsTest.Biology.AirwayDeposition.testDep`
* `DomainsTest.Biology.AirwayDeposition.testTree`
* `DomainsTest.Biology.AirwayDeposition.testFlow_ok`
* `DomainsTest.Biology.AirwayDeposition.test_escape_value`
* `DomainsTest.Biology.AirwayDeposition.testDep_mem`
* `DomainsTest.Biology.AirwayDeposition.testFlow_one`
* `DomainsTest.Biology.AirwayDeposition.testFlow_two`
-/

namespace DomainsTest.Biology.AirwayDeposition

open WantedExt.Biology.AirwayDepositionWanted
open MathlibExt.Probability.FiniteMarkovChain
open MeasureTheory

/-- Root with two terminal daughters. -/
private def testDaughters (k : Fin 3) : Option (Fin 3 × Fin 3) :=
  if k.val = 0 then some (1, 2) else none

/-- Asymmetric daughter flow fractions. -/
private noncomputable def testFlow (k : Fin 3) : ℝ :=
  if k.val = 1 then 1 / 4 else if k.val = 2 then 3 / 4 else 0

/-- Constant deposition probability strictly inside `(0, 1)`. -/
private noncomputable def testDep : Fin 3 → ℝ := fun _ => 1 / 2

private theorem testDep_mem (k : Fin 3) : testDep k ∈ Set.Icc (0 : ℝ) 1 := by
  show (1 / 2 : ℝ) ∈ Set.Icc 0 1
  norm_num [Set.mem_Icc]

private theorem testFlow_one : testFlow 1 = 1 / 4 := rfl

private theorem testFlow_two : testFlow 2 = 3 / 4 := rfl

private theorem testTree : IsRootedBinaryTree (0 : Fin 3) testDaughters := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k a b h
    fin_cases k
    · simp [testDaughters] at h
      obtain ⟨rfl, rfl⟩ := h
      decide
    · simp [testDaughters] at h
    · simp [testDaughters] at h
  · intro k
    fin_cases k
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨1, 2, by decide, Or.inl rfl⟩
    · exact Relation.ReflTransGen.single ⟨1, 2, by decide, Or.inr rfl⟩
  · intro k
    fin_cases k <;> simp only [IsDaughter] <;> decide
  · intro k p q
    fin_cases k <;> fin_cases p <;> fin_cases q <;> simp only [IsDaughter] <;> decide

private theorem testFlow_ok : ∀ k a b, testDaughters k = some (a, b) →
    0 ≤ testFlow a ∧ 0 ≤ testFlow b ∧ testFlow a + testFlow b = 1 := by
  intro k a b h
  fin_cases k
  · simp [testDaughters] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [testFlow_one, testFlow_two]
    refine ⟨by norm_num, by norm_num, by norm_num⟩
  · simp [testDaughters] at h
  · simp [testDaughters] at h

private theorem test_escape_value (k : Fin 3) :
    escapeProbability testDep testDep testDep k = 1 / 8 := by
  show (1 - 1 / 2) * (1 - 1 / 2) * (1 - 1 / 2) = (1 / 8 : ℝ)
  norm_num

example : ∃ P : StochasticMatrix (3 + 1),
    P.prob (segmentState 0) (segmentState 1) = 1 / 32 ∧
    P.prob (segmentState 0) (segmentState 2) = 3 / 32 ∧
    P.prob (segmentState 0) (capturedState 3) = 7 / 8 ∧
    P.prob (segmentState 1) (escapedState 3) = 1 / 8 ∧
    P.prob (segmentState 1) (capturedState 3) = 7 / 8 ∧
    P.prob (capturedState 3) (capturedState 3) = 1 ∧
    P.prob (escapedState 3) (escapedState 3) = 1 ∧
    P.prob (segmentState 0) (escapedState 3) = 0 ∧
    P.prob (segmentState 1) (segmentState 0) = 0 ∧
    P.prob (capturedState 3) (escapedState 3) = 0 ∧
    P.prob (escapedState 3) (capturedState 3) = 0 := by
  obtain ⟨P, hseg, hcapt, hesc, -, -, -, -, -⟩ :=
    exists_airwayDepositionChain 3 0 testDaughters testDep testDep testDep testFlow
      testTree testDep_mem testDep_mem testDep_mem testFlow_ok
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hseg 0 (segmentState 1)]
    have d0 : testDaughters 0 = some (1, 2) := by decide
    have n1 : segmentState (1 : Fin 3) ≠ capturedState 3 := by decide
    simp only [segmentTransition, ite_eq_right n1, d0]
    rw [ite_true, test_escape_value, testFlow_one]
    norm_num
  · rw [hseg 0 (segmentState 2)]
    have d0 : testDaughters 0 = some (1, 2) := by decide
    have n1 : segmentState (2 : Fin 3) ≠ capturedState 3 := by decide
    have n12 : segmentState (2 : Fin 3) ≠ segmentState (1 : Fin 3) := by decide
    simp only [segmentTransition, ite_eq_right n1, d0]
    rw [ite_eq_right n12, ite_true, test_escape_value, testFlow_two]
    norm_num
  · rw [hseg 0 (capturedState 3)]
    simp only [segmentTransition]
    rw [ite_true, test_escape_value]
    norm_num
  · rw [hseg 1 (escapedState 3)]
    have d1 : testDaughters 1 = none := by decide
    have n1 : escapedState 3 ≠ capturedState 3 := by decide
    simp only [segmentTransition, ite_eq_right n1, d1]
    rw [ite_true, test_escape_value]
  · rw [hseg 1 (capturedState 3)]
    simp only [segmentTransition]
    rw [ite_true, test_escape_value]
    norm_num
  · rw [hcapt (capturedState 3), ite_eq_left rfl]
  · rw [hesc (escapedState 3), ite_eq_left rfl]
  · rw [hseg 0 (escapedState 3)]
    have d0 : testDaughters 0 = some (1, 2) := by decide
    have n1 : escapedState 3 ≠ capturedState 3 := by decide
    have n2 : escapedState 3 ≠ segmentState (1 : Fin 3) := by decide
    have n3 : escapedState 3 ≠ segmentState (2 : Fin 3) := by decide
    simp only [segmentTransition, ite_eq_right n1, d0]
    rw [ite_eq_right n2, ite_eq_right n3]
  · rw [hseg 1 (segmentState 0)]
    have d1 : testDaughters 1 = none := by decide
    have n1 : segmentState (0 : Fin 3) ≠ capturedState 3 := by decide
    have n2 : segmentState (0 : Fin 3) ≠ escapedState 3 := by decide
    simp only [segmentTransition, ite_eq_right n1, d1]
    rw [ite_eq_right n2]
  · rw [hcapt (escapedState 3)]
    have n : escapedState 3 ≠ capturedState 3 := by decide
    rw [ite_eq_right n]
  · rw [hesc (capturedState 3)]
    have n : capturedState 3 ≠ escapedState 3 := by decide
    rw [ite_eq_right n]

example : ∃ μ : Measure (ℕ → Fin (3 + 1 + 1)),
    μ.map (fun ω => ω 1) {segmentState (1 : Fin 3)} =
      ENNReal.ofReal (1 / 32 : ℝ) := by
  obtain ⟨P, hseg, _, _, μ, hμ, _, hMC, hinit⟩ :=
    exists_airwayDepositionChain 3 0 testDaughters testDep testDep testDep testFlow
      testTree testDep_mem testDep_mem testDep_mem testFlow_ok
  have := hμ
  refine ⟨μ, ?_⟩
  have h1 : μ.map (fun ω : ℕ → Fin (3 + 1 + 1) => ω 1) =
      (μ.map (fun ω : ℕ → Fin (3 + 1 + 1) => ω 0)).bind (finiteChainKernel P) :=
    IsFiniteMarkovChain.map_succ_eq_bind hMC 0
  have h0 : μ.map (fun ω : ℕ → Fin (3 + 1 + 1) => ω 0) =
      Measure.dirac (segmentState (0 : Fin 3)) := by
    have hcongr : μ.map (fun ω : ℕ → Fin (3 + 1 + 1) => ω 0) =
        μ.map (fun _ : ℕ → Fin (3 + 1 + 1) => segmentState (0 : Fin 3)) :=
      Measure.map_congr hinit
    rw [hcongr, Measure.map_const, measure_univ, one_smul]
  rw [h1, h0, Measure.dirac_bind (finiteChainKernel P).measurable _]
  have hk := finiteChainKernel_apply P (segmentState (0 : Fin 3))
    ({segmentState (1 : Fin 3)} : Finset (Fin (3 + 1 + 1)))
  rw [Finset.coe_singleton, Finset.sum_singleton] at hk
  rw [hk]
  congr 1
  rw [hseg 0 (segmentState 1)]
  have d0 : testDaughters 0 = some (1, 2) := by decide
  have n1 : segmentState (1 : Fin 3) ≠ capturedState 3 := by decide
  simp only [segmentTransition, ite_eq_right n1, d0]
  rw [ite_true, test_escape_value, testFlow_one]
  norm_num

end DomainsTest.Biology.AirwayDeposition
