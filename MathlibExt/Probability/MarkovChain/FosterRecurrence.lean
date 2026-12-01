/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Kernel.Composition.Comp
public import MathlibExt.Probability.MarkovChainConstruction

/-!
# Recurrence of countable Markov chains

These definitions use the canonical law of a Markov chain on sequence space. A return must
occur strictly after the starting time. On a countable state space, integrating a nonnegative
function against a transition row is exactly the sum of its values weighted by that row.

## References

* P. J. Fitzsimmons, [*Foster–Liapunov criterion*](https://mathweb.ucsd.edu/~pfitz/downloads/courses/spring12/math280c/foster.pdf),
  Math 280C, Spring 2012, Theorem 1.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MarkovChainRecurrence

variable {S : Type*} [MeasurableSpace S]

/-- A kernel is irreducible if any state can be reached from any other state with positive
probability in some finite number of steps. Time zero is allowed for a state reaching itself. -/
def IsIrreducible (κ : Kernel S S) : Prop :=
  ∀ x y : S, ∃ n : ℕ, 0 < (κ ^ n) x {y}

/-- Positive-probability reachability between all ordered pairs characterizes irreducibility. -/
theorem isIrreducible_iff (κ : Kernel S S) :
    IsIrreducible κ ↔ ∀ x y : S, ∃ n : ℕ, 0 < (κ ^ n) x {y} := by
  rw [IsIrreducible]

/-- Paths that hit the specified state at a strictly positive time. -/
def returnPaths (x : S) : Set (ℕ → S) := {ω | ∃ n : ℕ, 0 < n ∧ ω n = x}

omit [MeasurableSpace S] in
/-- To belong to the return event, a path must hit the specified state at some time `n + 1`. -/
theorem mem_returnPaths {x : S} {ω : ℕ → S} :
    ω ∈ returnPaths x ↔ ∃ n : ℕ, ω (n + 1) = x := by
  unfold returnPaths
  change (∃ n : ℕ, 0 < n ∧ ω n = x) ↔ _
  constructor
  · rintro ⟨_ | n, hn, h⟩
    · exact (Nat.lt_irrefl 0 hn).elim
    · exact ⟨n, h⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, Nat.succ_pos n, hn⟩

/-- The positive-time return event is measurable when singletons of states are measurable. -/
theorem measurableSet_returnPaths [MeasurableSingletonClass S] (x : S) :
    MeasurableSet (returnPaths x) := by
  have heq : returnPaths x = ⋃ n : ℕ, (fun ω : ℕ → S => ω (n + 1)) ⁻¹' ({x} : Set S) := by
    ext ω
    simp only [mem_returnPaths, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
  rw [heq]
  exact MeasurableSet.iUnion fun n => (measurable_pi_apply (n + 1)) (measurableSet_singleton x)

/-- A Markov kernel is recurrent when its chain, started at any state, returns to that state
at some strictly positive time with probability one. -/
def IsRecurrent (κ : Kernel S S) [IsMarkovKernel κ] : Prop :=
  ∀ x : S, (MathlibExt.Probability.MarkovChainConstruction.markovChainMeasure κ
    (Measure.dirac x)) (returnPaths x) = 1

/-- Recurrence is the probability-one return condition under every point-mass initial law. -/
theorem isRecurrent_iff (κ : Kernel S S) [IsMarkovKernel κ] :
    IsRecurrent κ ↔ ∀ x : S,
      (MathlibExt.Probability.MarkovChainConstruction.markovChainMeasure κ
        (Measure.dirac x)) (returnPaths x) = 1 := by
  rw [IsRecurrent]

/-- The one-step expectation of a finite nonnegative function under the transition row at `x`.
The expectation is extended nonnegative because the function need not have finite mean. -/
noncomputable def stepMean (κ : Kernel S S) (f : S → ℝ≥0) (x : S) : ℝ≥0∞ :=
  ∫⁻ y, (f y : ℝ≥0∞) ∂κ x

/-- On a countable state space, the one-step expectation is the sum of values weighted by the
singleton transition probabilities. -/
theorem stepMean_eq_tsum [Countable S] [MeasurableSingletonClass S]
    (κ : Kernel S S) (f : S → ℝ≥0) (x : S) :
    stepMean κ f x = ∑' y, κ x {y} * (f y : ℝ≥0∞) := by
  simp only [stepMean, lintegral_countable', mul_comm]

end MarkovChainRecurrence
