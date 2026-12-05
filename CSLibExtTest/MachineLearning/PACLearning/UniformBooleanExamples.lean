/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PACLearning.UniformBooleanExamples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Cslib.MachineLearning.PACLearning MeasureTheory
open scoped ENNReal NNReal

local notation "cubeLaw" => Measure.uniformOfFinset Finset.univ

-- The definition unfolds from an importing module to its measure form.
example (A : Learner (Fin 1 → Bool) Bool 2) (C : ConceptClass (Fin 1 → Bool) Bool) (ε δ : ℝ≥0) :
    LearnsUniformExamples A C ε δ ↔ ∀ f ∈ C, Measure.pi (fun _ : Fin 2 => cubeLaw)
      {s : Fin 2 → Fin 1 → Bool | (ε : ℝ≥0∞) < trueError cubeLaw f (A fun j => (s j, f (s j)))} ≤
        (δ : ℝ≥0∞) :=
  Iff.rfl

private def no : (Fin 1 → Bool) → Bool := fun _ => false
private def yes : (Fin 1 → Bool) → Bool := fun _ => true

-- Of the two one-bit inputs, a constant hypothesis disagrees with the projection on exactly one.
example : trueError cubeLaw (fun x : Fin 1 → Bool => x 0) no = 1 / 2 := by
  have h : {x : Fin 1 → Bool | no x ≠ x 0} = {fun _ => true} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hb : x 0 = true := by cases h0 : x 0 <;> simp_all [no]
      funext i
      exact Subsingleton.elim i 0 ▸ hb
    · rintro rfl
      decide
  rw [uniformError_eq_count, h]
  simp

private theorem uniformError_const (b : Bool) :
    trueError cubeLaw no (fun _ => b) = if b then 1 else 0 := by
  cases b
  · simp [uniformError_eq_count, no]
  · simp [uniformError_eq_count, no, ENNReal.div_self]

-- A zero-dimensional cube has one input, not zero; opposite hypotheses have error one.
example : trueError cubeLaw (fun _ : Fin 0 → Bool => false) (fun _ => true) = 1 := by
  rw [uniformError_eq_count]
  simp

-- With the unique empty sample, a constant correct answer already learns the singleton class.
example : LearnsUniformExamples (m := 0) (fun _ => no) {no} 0 0 := by
  rw [learnsUniformExamples_iff_count]
  simp only [Set.mem_singleton_iff, forall_eq]
  have h : trueError cubeLaw no no = 0 := uniformError_const false
  simp [h]

-- With the unique empty sample, an always wrong hypothesis fails with probability one.
example : ¬ LearnsUniformExamples (m := 0) (fun _ => yes) {no} 0 0 := by
  rw [learnsUniformExamples_iff_count]
  simp only [Set.mem_singleton_iff, forall_eq]
  have h : trueError cubeLaw no yes = 1 := uniformError_const true
  simp [h]

-- Error equal to the tolerance is not a failure.
example : LearnsUniformExamples (m := 0) (fun _ => yes) {no} 1 0 := by
  rw [learnsUniformExamples_iff_count]
  simp only [Set.mem_singleton_iff, forall_eq]
  have h : trueError cubeLaw no yes = 1 := uniformError_const true
  simp [h]

-- The learner can recover the constant-true target from its received label alone.
example : LearnsUniformExamples (m := 1) (fun S _ => (S 0).2) {yes} 0 0 := by
  rw [learnsUniformExamples_iff_count]
  simp only [Set.mem_singleton_iff, forall_eq]
  have h : trueError cubeLaw yes yes = 0 := by simp [uniformError_eq_count]
  change (({s : Fin 1 → Fin 1 → Bool | (0 : ℝ≥0∞) < trueError cubeLaw yes yes}.ncard : ℝ≥0∞) /
    ((2 : ℝ≥0∞) ^ 1) ^ 1) ≤ 0
  simp [h]

private def bothExamples : Learner (Fin 1 → Bool) Bool 2 :=
  fun S _ => (S 0).1 0 && (S 1).1 0

private theorem bad_samples :
    {s : Fin 2 → Fin 1 → Bool | (0 : ℝ≥0∞) <
      trueError cubeLaw no (bothExamples fun j => (s j, no (s j)))} = {fun _ _ => true} := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  change (0 : ℝ≥0∞) < trueError cubeLaw no (fun _ => s 0 0 && s 1 0) ↔ s = fun _ _ => true
  rw [uniformError_const]
  constructor
  · intro hs
    have hb : s 0 0 = true ∧ s 1 0 = true := by
      cases h₀ : s 0 0 <;> cases h₁ : s 1 0 <;> simp_all
    funext j i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    fin_cases j
    · exact hb.1
    · exact hb.2
  · rintro rfl
    simp

-- Only the sample (true, true) fails out of the four ordered samples, with replacement.
example (δ : ℝ≥0) : LearnsUniformExamples bothExamples {no} 0 δ ↔ (1 / 4 : ℝ≥0∞) ≤ δ := by
  rw [learnsUniformExamples_iff_count]
  simp only [Set.mem_singleton_iff, forall_eq, ENNReal.coe_zero]
  rw [bad_samples, Set.ncard_singleton]
  norm_num
