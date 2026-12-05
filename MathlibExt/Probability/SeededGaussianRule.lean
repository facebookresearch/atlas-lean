/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.FiniteKernelLearner

/-!
# Finite-state Gaussian experiments with a single random seed

Conditioning on the seed makes every action and terminal estimate deterministic.
The recursion represents a stopped run by its original time and state, so later rows
cannot change a recorded stop. The associated stochastic rule has a single reachable
run state for every fixed seed and observation array.

Source: the ATLAS article *Seeded finite-state noiseless Gaussian learner* and its
pinned `NoiselessRegression` model.
-/

@[expose] public section

namespace MathlibExt.Probability

open MeasureTheory ProbabilityTheory FiniteKernelLearner
open scoped ENNReal

/-- A rule with deterministic actions and unit-vector output after its seed is fixed. -/
structure SeededGaussianRule (Ξ : Type*) (d M T : ℕ) where
  /-- Time-zero decision before a row is read. -/
  initial : Ξ → Action M
  /-- Decision after the next labelled row, given the current active state. -/
  transition : Ξ → Fin T → State M → Observation d → Action M
  /-- Output indexed by the seed and its absorbing time–state tag. -/
  output : Ξ → Tag M T → UnitSphere d

namespace SeededGaussianRule

variable {Ξ : Type*} {d M T : ℕ}

/-- Deterministic run after `k` rows, ignoring any rows beyond the horizon. -/
noncomputable def run (K : SeededGaussianRule Ξ d M T) (ξ : Ξ) (obs : Fin T → Observation d) :
    ℕ → RunState M T
  | 0 => destination 0 (K.initial ξ)
  | k + 1 => if hk : k < T then
      match run K ξ obs k with
      | .inl q => destination (⟨k, hk⟩ : Fin T).succ (K.transition ξ ⟨k, hk⟩ q (obs ⟨k, hk⟩))
      | .inr t => .inr t
    else run K ξ obs k

/-- A fixed seed gives a kernel learner with point masses for actions and outputs. -/
noncomputable def toKernel (K : SeededGaussianRule Ξ d M T) (ξ : Ξ) :
    FiniteKernelLearner d M T where
  initial := PMF.pure (K.initial ξ)
  transition i q y := PMF.pure (K.transition ξ i q y)
  output t := Measure.dirac (K.output ξ t)
  output_probability _ := inferInstanceAs (IsProbabilityMeasure (Measure.dirac _))

/-- The full stochastic state law conditional on seed and observations is exactly the
point mass on the deterministic state, at every prefix and past the horizon. -/
theorem run_toKernel (K : SeededGaussianRule Ξ d M T) (ξ : Ξ) (obs : Fin T → Observation d)
    (k : ℕ) : (K.toKernel ξ).run obs k = PMF.pure (K.run ξ obs k) := by
  induction k with
  | zero => simp [FiniteKernelLearner.run_zero, run, toKernel]
  | succ k ih =>
    by_cases hk : k < T
    · rw [FiniteKernelLearner.run_succ _ _ _ hk, ih, run, dite_eq_left hk]
      cases h : K.run ξ obs k with
      | inl q => simp [FiniteKernelLearner.step_active, toKernel]
      | inr t => simp
    · rw [FiniteKernelLearner.run_succ_of_le _ _ (Nat.le_of_not_gt hk), ih, run, dite_eq_right hk]

/-- Unit-vector estimate at the tagged terminal state of the experiment with signal `s`. -/
noncomputable def estimate (K : SeededGaussianRule Ξ d M T) (ξ : Ξ) (s : UnitSphere d)
    (rows : Rows d T) : UnitSphere d :=
  K.output ξ (terminalTag (K.run ξ (labelledRows s rows) T))

variable [MeasurableSpace Ξ]

/-- Measurability of the seeded experiment. The reference law on transitions uses an independent
Lebesgue label; admissibility separately tests the actual estimates on the noiseless row laws. -/
structure Admissible (K : SeededGaussianRule Ξ d M T) (ρ : Measure Ξ) : Prop where
  initial : AEMeasurable K.initial ρ
  transition : ∀ i q, AEMeasurable (fun z : Ξ × Observation d ↦ K.transition z.1 i q z.2)
    (ρ.prod (observationReference d))
  output : ∀ t, AEMeasurable (fun ξ ↦ K.output ξ t) ρ
  fixed : ∀ s, AEMeasurable (fun z : Ξ × Rows d T ↦ K.estimate z.1 s z.2)
    (ρ.prod (SubsphereRegression.FixedStream.rowsLaw (Row d) T))
  joint : AEMeasurable (fun z : UnitSphere d × (Ξ × Rows d T) ↦ K.estimate z.2.1 z.1 z.2.2)
    ((sphereLaw d).prod (ρ.prod (SubsphereRegression.FixedStream.rowsLaw (Row d) T)))

/-- Mass of the fixed-signal angular success event under independent seed and rows. For an
admissible rule the event is null-measurable, giving its probability. -/
noncomputable def fixedSuccess (K : SeededGaussianRule Ξ d M T) (ρ : Measure Ξ)
    [IsProbabilityMeasure ρ] (ε : ℝ) (s : UnitSphere d) : ℝ≥0∞ :=
  (ρ.prod (SubsphereRegression.FixedStream.rowsLaw (Row d) T))
    {z | angularError s (K.estimate z.1 s z.2) ≤ ε}

/-- Mass of the angular success event under independent signal, seed, and Gaussian rows. The
sphere prior is normalized in positive dimension; admissibility makes the event null-measurable. -/
noncomputable def sphereSuccess (K : SeededGaussianRule Ξ d M T) (ρ : Measure Ξ)
    [IsProbabilityMeasure ρ] (ε : ℝ) : ℝ≥0∞ :=
  ((sphereLaw d).prod (ρ.prod (SubsphereRegression.FixedStream.rowsLaw (Row d) T)))
    {z | angularError z.1 (K.estimate z.2.1 z.1 z.2.2) ≤ ε}

end SeededGaussianRule
end MathlibExt.Probability
