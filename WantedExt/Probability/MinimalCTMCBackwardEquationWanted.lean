/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import WantedExt.Probability.MinimalCTMCWanted

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- **Minimal backward equation for a countable CTMC.**

The transition entries of the minimal chain for a stable conservative rate matrix on a
nonempty countable discrete state space solve the backward equation and are the least
nonnegative solution with initial matrix the identity. Stability is per state, encoded by the
finite exit rates `q i`; neither a uniform rate bound nor non-explosion is assumed.

The measures `μ i` have the minimal jump-and-holding-time input law started at `i`, and `p`
records real probabilities of the original states, excluding the cemetery state. Real time is
converted with `Real.toNNReal`; all claims concern nonnegative times. At positive times the
derivative is ordinary, and at zero it is within `Ici 0`. Every rate series in the backward
equation converges. Competing families need only be nonnegative solutions: no stochasticity,
boundedness, or local bound on their infinite rate sums is required.

Source: C. Goldschmidt, *SB3.1 Applied Probability*, Hilary Term 2021 notes, Theorem 4.15,
pp. 18–19.

Source: J. R. Norris, *Markov Chains* (1997), §2.8. -/
theorem_wanted minimalCTMC_backwardEquation_and_minimal {I : Type*}
    [Nonempty I] [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    (Q : I → I → ℝ) (q : I → ℝ≥0)
    (h_nonneg : ∀ i j, i ≠ j → 0 ≤ Q i j)
    (h_diagonal : ∀ i, (q i : ℝ) = -Q i i)
    (h_conservative : ∀ i, HasSum (fun j : {j : I // j ≠ i} => Q i j) (q i : ℝ))
    (μ : I → Measure ((ℕ → I) × (ℕ → ℝ≥0∞)))
    (h_input : ∀ i, HasMinimalCTMCInputLaw Q q
      (⟨Measure.dirac i, inferInstance⟩ : ProbabilityMeasure I) (μ i)) :
    let p : I → I → ℝ → ℝ := fun i j t =>
      (μ i).real {ω | minimalCTMCPath ω t.toNNReal = Sum.inl j}
    (∀ i, p i i 0 = 1) ∧
    (∀ i j, i ≠ j → p i j 0 = 0) ∧
    (∀ i j t, 0 ≤ t → 0 ≤ p i j t) ∧
    (∀ i j t, 0 ≤ t → Summable (fun k => Q i k * p k j t)) ∧
    (∀ i j t, 0 < t → HasDerivAt (p i j) (∑' k, Q i k * p k j t) t) ∧
    (∀ i j, HasDerivWithinAt (p i j) (∑' k, Q i k * p k j 0) (Ici 0) 0) ∧
    ∀ (r : I → I → ℝ → ℝ)
      (h_r_nonneg : ∀ i j t, 0 ≤ t → 0 ≤ r i j t)
      (h_r_initial : (∀ i, r i i 0 = 1) ∧ ∀ i j, i ≠ j → r i j 0 = 0)
      (h_r_summable : ∀ i j t, 0 ≤ t → Summable (fun k => Q i k * r k j t))
      (h_r_deriv : ∀ i j t, 0 < t →
        HasDerivAt (r i j) (∑' k, Q i k * r k j t) t)
      (h_r_deriv_zero : ∀ i j,
        HasDerivWithinAt (r i j) (∑' k, Q i k * r k j 0) (Ici 0) 0),
      ∀ i j t, 0 ≤ t → p i j t ≤ r i j t

end ProbabilityTheory
