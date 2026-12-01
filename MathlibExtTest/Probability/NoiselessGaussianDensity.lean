/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.NoiselessGaussianDensity

/-! Regression tests for label and observation laws and their pointwise conventions. -/

open Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Topology

namespace MathlibExt.Probability.NoiselessGaussianDensity

-- A Dirac signal has exactly one possible whole label vector, not independent label coordinates.
example {d m : ℕ} (s : Space d) (A : Rows d m) :
    labelLaw (Measure.dirac s) A id = Measure.dirac (labels A s) := by
  unfold labelLaw
  exact Measure.map_dirac s

-- Closed cubes contain their boundary, unlike a strict-distance convention.
example : (fun _ : Fin 1 => (1 : ℝ)) ∈ closedLabelCube (fun _ => 0) 1 := by
  intro _
  simp

-- With zero rows, all labelled tuples satisfy every coordinate inequality vacuously.
example (y : Labels 0) : closedLabelCube y (-1) = Set.univ := by
  ext z
  exact ⟨fun _ => trivial, fun _ i => i.elim0⟩

-- The original joint law, rather than merely its signal or message marginal, survives extension.
example {d m n : ℕ} (μ : Measure (Experiment d m Bool)) [IsProbabilityMeasure μ] :
    (freshExtension μ n).fst = μ := freshExtension_fst μ n

-- Concatenation places the fresh rows after, not before, the old ones.
example {d m n : ℕ} (p : Experiment d m Bool × Rows d n) (i : Fin n) :
    (joinRows p).2.2 (Fin.natAdd m i) = p.2 i := by
  simp [joinRows]

-- The same row is still in the joint observation; the message is carried along with it.
example {d m : ℕ} (s : Signal d) (msg : Bool) (A : Rows d m) (i : Fin m) :
    (observe (s, msg, A)).2.1 = msg ∧ (observe (s, msg, A)).2.2 i = ⟪A i, s.val⟫ :=
  ⟨rfl, rfl⟩

-- The row `A` occurs only with the true message, even though the signal is deterministic.
example {d m : ℕ} (s : Signal d) (A B : Rows d m) (hAB : A ≠ B) :
    observationLaw (Measure.dirac (s, true, A) + Measure.dirac (s, false, B))
      {x | x.1 = A ∧ x.2.1 = false} = 0 := by
  let U : Set (Rows d m × (Bool × Labels m)) := {x | x.1 = A ∧ x.2.1 = false}
  have hU : MeasurableSet U :=
    ((measurableSet_singleton A).preimage measurable_fst).inter
      ((measurableSet_singleton false).preimage (measurable_fst.comp measurable_snd))
  have hpre := measurable_observe hU
  have h₁ : (s, true, A) ∉ observe ⁻¹' U := by simp [U, observe]
  have h₂ : (s, false, B) ∉ observe ⁻¹' U := by simp [U, observe, hAB.symm]
  change observationLaw _ U = 0
  rw [observationLaw_apply _ hU, add_apply, Measure.dirac_apply' _ hpre,
    Measure.dirac_apply' _ hpre, Set.indicator_of_notMem h₁, Set.indicator_of_notMem h₂, zero_add]

-- A zero input law also gives no mass to balls or to the Gaussian-smoothed observations.
example {d m : ℕ} (A : Rows d m) (y : Space m) (δ : ℝ) :
    ballAverage (0 : Measure (Space d)) A y δ = 0 := by
  simp [ballAverage]

example {d m : ℕ} (A : Rows d m) (y : Labels m) (δ : ℝ) :
    gaussianRegularization (0 : Measure (Space d)) A y δ = 0 := by
  simp [gaussianRegularization]

-- The totalized real limit is not an arbitrary default on a convergent constant sequence.
example (x : ℝ) : realLimitOrZero (fun _ => x) = x := realLimitOrZero_of_tendsto tendsto_const_nhds

end MathlibExt.Probability.NoiselessGaussianDensity
