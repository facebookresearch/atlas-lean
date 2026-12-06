/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/NoiselessRegression.lean`, lines 33–94 (OpenAI, `openai/math`):
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6
The source file has no separate copyright notice. The project is licensed under Apache-2.0
(https://www.apache.org/licenses/LICENSE-2.0). Authors: Anonymous (source file history).
Adapted portions: the seeded learner data, its run, terminal tag and estimate, the
admissibility conditions, and the fixed-signal and uniform-prior success masses.
-/

module

public import MathlibExt.Probability.FiniteKernelLearner

/-!
# Finite-state Gaussian experiments with a single random seed

Conditioning on the seed makes every action and terminal estimate deterministic.
The recursion represents a stopped run by its original time and state, so later rows
cannot change a recorded stop. The associated stochastic rule has a single reachable
run state for every fixed seed and observation array.

Source: `lean/ComparatorChallenges/NoiselessRegression.lean`, lines 33–94, in `openai/math` at
<https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/NoiselessRegression.lean#L33-L94>,
the model pinned by the ATLAS article *Seeded finite-state noiseless Gaussian learner*.
-/

@[expose] public section

namespace MathlibExt.Probability

open MeasureTheory ProbabilityTheory FiniteKernelLearner
open scoped ENNReal

/-- A seeded rule for `T` labelled rows in dimension `d` with `2 ^ M` active states. For each
seed `ξ` it gives the initial action `initial ξ`, taken before any row is read; the transition
`transition ξ i q y`, the action taken in active state `q` on reading the labelled row `y` at
time `i + 1`; and the unit-vector output `output ξ t` for each time–state tag `t`. -/
structure SeededGaussianRule (Ξ : Type*) (d M T : ℕ) where
  /-- Time-zero decision before a row is read. -/
  initial : Ξ → Action M
  /-- Decision after a labelled row, given the current active state: index `i` is the row read
  at time `i + 1`. -/
  transition : Ξ → Fin T → State M → Observation d → Action M
  /-- Output indexed by the seed and its absorbing time–state tag. -/
  output : Ξ → Tag M T → UnitSphere d

namespace SeededGaussianRule

variable {Ξ : Type*} {d M T : ℕ}

/-- Deterministic run state after `k` steps. Step `0` is `destination 0 (initial ξ)`. For
`k < T`, an active state `q` at step `k` moves to
`destination (k + 1) (transition ξ k q (obs k))` at step `k + 1`, and a tag stays as it is. For
`k ≥ T`, step `k + 1` equals step `k`, so the run is constant after the horizon. -/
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

/-- Unit-vector estimate of the experiment with signal `s`: the output at the seed and the
terminal tag of the run on the exactly labelled rows,
`output ξ (terminalTag (run ξ (labelledRows s rows) T))`. -/
noncomputable def estimate (K : SeededGaussianRule Ξ d M T) (ξ : Ξ) (s : UnitSphere d)
    (rows : Rows d T) : UnitSphere d :=
  K.output ξ (terminalTag (K.run ξ (labelledRows s rows) T))

variable [MeasurableSpace Ξ]

/-- Almost-everywhere measurability of the seeded experiment: the initial action and each
tagged output are a.e.-measurable under `ρ`; each transition is a.e.-measurable under `ρ` times
the reference law of a standard Gaussian row with an independent Lebesgue label (a reference
law, not the observation law); the estimate for each fixed signal is a.e.-measurable under `ρ`
times the law of `T` independent standard Gaussian rows; and the estimate is a.e.-measurable
jointly in the signal under `sphereLaw d` times that product. -/
structure Admissible (K : SeededGaussianRule Ξ d M T) (ρ : Measure Ξ) : Prop where
  initial : AEMeasurable K.initial ρ
  transition : ∀ i q, AEMeasurable (fun z : Ξ × Observation d ↦ K.transition z.1 i q z.2)
    (ρ.prod (observationReference d))
  output : ∀ t, AEMeasurable (fun ξ ↦ K.output ξ t) ρ
  fixed : ∀ s, AEMeasurable (fun z : Ξ × Rows d T ↦ K.estimate z.1 s z.2)
    (ρ.prod (SubsphereRegression.FixedStream.rowsLaw (Row d) T))
  joint : AEMeasurable (fun z : UnitSphere d × (Ξ × Rows d T) ↦ K.estimate z.2.1 z.1 z.2.2)
    ((sphereLaw d).prod (ρ.prod (SubsphereRegression.FixedStream.rowsLaw (Row d) T)))

/-- Mass of the fixed-signal success event `{arccos ⟪s, ŝ⟫ ≤ ε}`, where `ŝ` is the estimate
from the exactly labelled rows, under `ρ` times the law of `T` independent standard Gaussian
rows. It is the outer measure when the event is not measurable. -/
noncomputable def fixedSuccess (K : SeededGaussianRule Ξ d M T) (ρ : Measure Ξ)
    [IsProbabilityMeasure ρ] (ε : ℝ) (s : UnitSphere d) : ℝ≥0∞ :=
  (ρ.prod (SubsphereRegression.FixedStream.rowsLaw (Row d) T))
    {z | angularError s (K.estimate z.1 s z.2) ≤ ε}

/-- Mass of the success event `{arccos ⟪s, ŝ⟫ ≤ ε}`, where `ŝ` is the estimate from the exactly
labelled rows, with the signal `s` drawn from `sphereLaw d`, under `sphereLaw d` times `ρ` times
the law of `T` independent standard Gaussian rows. It is the outer measure when the event is not
measurable. The sphere prior is normalized in positive dimension. -/
noncomputable def sphereSuccess (K : SeededGaussianRule Ξ d M T) (ρ : Measure Ξ)
    [IsProbabilityMeasure ρ] (ε : ℝ) : ℝ≥0∞ :=
  ((sphereLaw d).prod (ρ.prod (SubsphereRegression.FixedStream.rowsLaw (Row d) T)))
    {z | angularError z.1 (K.estimate z.2.1 z.1 z.2.2) ≤ ε}

end SeededGaussianRule
end MathlibExt.Probability
