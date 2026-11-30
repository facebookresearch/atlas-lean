/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Random.DDGTree

/-! # Regression checks for discrete distribution generating trees -/

open Cslib.Algorithms.Lean.Sampling MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

private def rootLeaf : DDGTree Bool where
  eval := fun _ => some true
  absorbing := by simp

private def firstBit : DDGTree Bool where
  eval := List.head?
  absorbing := by
    intro w u a h
    cases w with
    | nil => simp at h
    | cons => exact h

private def neverStops : DDGTree Bool where
  eval := fun _ => none
  absorbing := by simp

-- Check evaluation and absorption on concrete prefixes, including the root, both
-- outcomes after one flip, and an extension beginning with the same first bit.
example : firstBit.evalPrefix 0 (fun _ => true) = none := rfl
example : firstBit.evalPrefix 1 (fun _ => true) = some true := rfl
example : firstBit.evalPrefix 1 (fun _ => false) = some false := rfl
example : firstBit.evalPrefix 3 (fun n => n == 0) = some true := rfl

private theorem rootLeaf_time (bits : ℕ → Bool) : rootLeaf.stopTime bits = 0 := by
  classical
  have h : ∃ n, rootLeaf.evalPrefix n bits ≠ none := ⟨0, by simp [DDGTree.evalPrefix, rootLeaf]⟩
  rw [DDGTree.stopTime, dite_eq_left h, (Nat.find_eq_zero h).2 (by simp [DDGTree.evalPrefix, rootLeaf])]
  rfl

private theorem firstBit_time (bits : ℕ → Bool) : firstBit.stopTime bits = 1 := by
  classical
  have h : ∃ n, firstBit.evalPrefix n bits ≠ none := ⟨1, by
    simp [DDGTree.evalPrefix, firstBit, List.ofFn_succ]⟩
  have hmin : Nat.find h = 1 := by
    apply (Nat.find_eq_iff h).2
    constructor
    · simp [DDGTree.evalPrefix, firstBit, List.ofFn_succ]
    · intro n hn
      have hn0 : n = 0 := by omega
      simp [hn0, DDGTree.evalPrefix, firstBit]
  rw [DDGTree.stopTime, dite_eq_left h, hmin]
  rfl

private theorem neverStops_time (bits : ℕ → Bool) : neverStops.stopTime bits = ⊤ := by
  simp [DDGTree.stopTime, DDGTree.evalPrefix, neverStops]

-- An immediate leaf generates a point mass, regardless of the coin bias.
example (ρ : unitInterval) : rootLeaf.Generates ρ (PMF.pure true) := by
  have hout (bits : ℕ → Bool) : rootLeaf.output bits = some true := by
    rw [DDGTree.output, rootLeaf_time]
    rfl
  intro b
  cases b <;> simp [DDGTree.outputMass, hout, PMF.pure_apply]

example (ρ : unitInterval) (w : ℕ → ℝ≥0) : rootLeaf.expectedCost ρ w = 0 := by
  simp [DDGTree.expectedCost, DDGTree.prefixMass, DDGTree.evalPrefix, rootLeaf]

private theorem firstBit_output (bits : ℕ → Bool) : firstBit.output bits = some (bits 0) := by
  rw [DDGTree.output, firstBit_time]
  rfl

-- Independently identify the output event with a single-coordinate cylinder.
private theorem firstBit_mass (ρ : unitInterval) (b : Bool) :
    firstBit.outputMass ρ b = bernoulliMeasure true false ρ {b} := by
  have h : {bits | firstBit.output bits = some b} =
      (fun bits : ℕ → Bool => bits 0) ⁻¹' {b} := by
    ext bits
    simp [firstBit_output]
  rw [DDGTree.outputMass, h, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton b),
    DDGTree.coinStream, Measure.infinitePi_map_eval]

example (ρ : unitInterval) : firstBit.outputMass ρ true = unitInterval.toNNReal ρ := by
  rw [firstBit_mass]
  exact bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp)

example (ρ : unitInterval) :
    firstBit.outputMass ρ false = unitInterval.toNNReal (unitInterval.symm ρ) := by
  rw [firstBit_mass]
  exact bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) (by simp)

example (b : Bool) : firstBit.outputMass 0 b = (PMF.pure false : PMF Bool) b := by
  rw [firstBit_mass]
  cases b <;> simp [PMF.pure_apply]

example (b : Bool) : firstBit.outputMass 1 b = (PMF.pure true : PMF Bool) b := by
  rw [firstBit_mass]
  cases b <;> simp [PMF.pure_apply]

example (ρ : unitInterval) (w : ℕ → ℝ≥0) : firstBit.expectedCost ρ w = w 0 := by
  simp only [DDGTree.expectedCost]
  rw [tsum_eq_single 0]
  · simp [DDGTree.prefixMass, DDGTree.evalPrefix, firstBit]
  · intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => simp [DDGTree.prefixMass, DDGTree.evalPrefix, firstBit, List.ofFn_succ]

-- A two-bit prefix checks the product law and chronological bit order.
private def firstTwo : DDGTree (Bool × Bool) where
  eval
    | a :: b :: _ => some (a, b)
    | _ => none
  absorbing := by
    intro w u a h
    cases w with
    | nil => simp at h
    | cons b w =>
      cases w with
      | nil => simp at h
      | cons => exact h

example (ρ : unitInterval) :
    firstTwo.prefixMass ρ 2 (some (true, false)) =
      bernoulliMeasure true false ρ {true} * bernoulliMeasure true false ρ {false} := by
  let S : ℕ → Set Bool := fun n => if n = 0 then {true} else {false}
  have h : {bits | firstTwo.evalPrefix 2 bits = some (true, false)} =
      Set.pi (↑({0, 1} : Finset ℕ)) S := by
    ext bits
    simp [DDGTree.evalPrefix, firstTwo, List.ofFn_succ, S]
  have hS (i : ℕ) : MeasurableSet (S i) := by
    unfold S
    split <;> exact measurableSet_singleton _
  rw [DDGTree.prefixMass, h, DDGTree.coinStream, Measure.infinitePi_pi _ (fun i _ => hS i)]
  simp [S]

example (ρ : unitInterval) (b : Bool) : neverStops.outputMass ρ b = 0 := by
  simp [DDGTree.outputMass, DDGTree.output, neverStops_time]

example (ρ : unitInterval) : neverStops.expectedCost ρ (fun _ => 1) = ⊤ := by
  simp [DDGTree.expectedCost, DDGTree.prefixMass, DDGTree.evalPrefix, neverStops]

-- Client example: the public convergence theorem gives the limit of the one-bit
-- sampler's finite-depth success probabilities, with the limit computed above.
example (ρ : unitInterval) :
    Filter.Tendsto (fun n => firstBit.prefixMass ρ n (some true)) Filter.atTop
      (𝓝 (bernoulliMeasure true false ρ {true})) := by
  rw [← firstBit_mass]
  exact firstBit.tendsto_prefixMass ρ true
