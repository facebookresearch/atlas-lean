/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Probabilistic.DiscreteTimeMarkovChain
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Cslib.Probabilistic
open DTMC

-- The designated initial state is 0, but the sample paths below start at 7.
private noncomputable def counter : DTMC ℕ Unit where
  initial := 0
  transition i := PMF.pure (i + 1)
  label i := if i = 7 then {()} else ∅

example : counter.initial ≠ 7 ∧ () ∈ counter.label 7 ∧ () ∉ counter.label 8 := by
  simp [counter]

private def counterStart : counter.FinitePath 7 0 where
  states := fun _ ↦ 7
  starts := rfl
  step_pos := nofun

private def counterRun : counter.InfinitePath 7 where
  states i := 7 + i
  starts := rfl
  step_pos i := by simp [counter, PMF.pure_apply, Nat.add_assoc]

-- Even the first zero-probability transition is disallowed, for finite and infinite paths.
example : ¬ ∃ p : counter.FinitePath 7 1, p.states 1 = 7 := by
  rintro ⟨p, hp⟩
  have h := p.step_pos 0
  change 0 < counter.transition (p.states 0) (p.states 1) at h
  simp [p.starts, hp, counter, PMF.pure_apply] at h

example : ¬ ∃ p : counter.InfinitePath 7, p.states 1 = 7 := by
  rintro ⟨p, hp⟩
  simpa [p.starts, hp, counter, PMF.pure_apply] using p.step_pos 0

-- There is no transition factor in the zero-step path, and its cylinder has full mass.
example : counterStart.probability = 1 := by
  rw [FinitePath.probability_eq_of_transitions counterStart (fun _ ↦ 0) nofun]
  simp

example : counter.pathMeasure 7 (cylinder counterStart) = 1 := by
  rw [cylinder_zero, measure_univ]

-- An independent point-mass law for the deterministic chain, used as a uniqueness client.
example : (Measure.dirac counterRun : Measure (counter.InfinitePath 7)) = counter.pathMeasure 7 := by
  apply pathMeasure_unique
  intro n p
  have hstep (i : Fin n) : p.states i.succ = p.states i.castSucc + 1 := by
    have h := p.step_pos i
    by_contra hne
    simp [counter, PMF.pure_apply, hne] at h
  have heq (i : Fin (n + 1)) : p.states i = 7 + i := by
    induction i using Fin.induction with
    | zero => exact p.starts
    | succ i ih => rw [hstep, ih]; rfl
  have hm : counterRun ∈ cylinder p := mem_cylinder_iff.mpr fun i ↦ (heq i).symm
  rw [Measure.dirac_apply' _ (measurableSet_cylinder p), indicator_of_mem hm,
    FinitePath.probability_eq_of_transitions p (fun _ ↦ 1)]
  · simp
  · intro i
    simp [counter, PMF.pure_apply, hstep i]

private noncomputable def weights (x y : Bool) : NNReal :=
  if x then (if y then 1 / 4 else 3 / 4) else 1 / 2

private noncomputable def branching : DTMC Bool Unit where
  initial := false
  transition x := PMF.ofFintype (fun y ↦ weights x y) (by
    rw [Fintype.sum_bool, ← ENNReal.coe_add]
    congr 1
    cases x <;> norm_num [weights])
  label := fun _ ↦ ∅

private theorem false_to_true : branching.transition false true = 1 / 2 := by
  simp [branching, PMF.ofFintype_apply, weights]

private theorem true_to_true : branching.transition true true = 1 / 4 := by
  simp [branching, PMF.ofFintype_apply, weights]

private theorem branching_pos (x y : Bool) : 0 < branching.transition x y := by
  cases x <;> cases y <;> norm_num [branching, PMF.ofFintype_apply, weights]

private def twoSteps : branching.FinitePath false 2 where
  states := ![false, true, true]
  starts := rfl
  step_pos i := by
    fin_cases i
    · change 0 < branching.transition false true
      rw [false_to_true]
      norm_num
    · change 0 < branching.transition true true
      rw [true_to_true]
      norm_num

private def returns : branching.InfinitePath false where
  states i := decide (i = 1)
  starts := rfl
  step_pos i := branching_pos (decide (i = 1)) (decide (i + 1 = 1))

-- Both runs take the first step; only the run that stays at true is in the two-step cylinder.
private def stays : branching.InfinitePath false where
  states i := decide (i ≠ 0)
  starts := rfl
  step_pos i := branching_pos (decide (i ≠ 0)) (decide (i + 1 ≠ 0))

example : stays ∈ cylinder twoSteps := by
  apply mem_cylinder_iff.mpr
  intro i
  fin_cases i <;> rfl

example : returns ∉ cylinder twoSteps := by
  intro h
  have hlast := mem_cylinder_iff.mp h (Fin.last 2)
  change false = true at hlast
  contradiction

-- Hand-compute the two unequal factors without the path-measure theorem.
private theorem twoSteps_probability : twoSteps.probability = 1 / 8 := by
  rw [FinitePath.probability_eq_of_transitions twoSteps ![1 / 2, 1 / 4]]
  · rw [Fin.prod_univ_two]
    change (1 / 2 : ℝ≥0∞) * (1 / 4) = 1 / 8
    have h : (1 / 2 : NNReal) * (1 / 4) = 1 / 8 := by norm_num
    simpa [ENNReal.coe_div] using congrArg (fun x : NNReal ↦ (x : ℝ≥0∞)) h
  · intro i
    fin_cases i
    · exact false_to_true
    · exact true_to_true

-- Cylinder-law client on a branching chain.
example : branching.pathMeasure false (cylinder twoSteps) = 1 / 8 := by
  rw [pathMeasure_cylinder, twoSteps_probability]

end Cslib.Probabilistic
