/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Probability.Distributions.Poisson.Basic
public import MathlibExt.Analysis.ODE.ConstantInputRelaxation

/-! # Poisson counts from a steady source -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace WantedExt.Physics

open MathlibExt.Biology.Dynamics.FeedForwardLoop (relaxation)
open MathlibExt.Biology.Biophysics.CompartmentKinetics (amount amount_bolus)

/-- The equal-rate chain, with unit initial amount in its zero-count member. -/
public noncomputable def steadySourceCounts (rate : ℝ) : ℕ → ℝ → ℝ
  | 0 => amount rate 0 1
  | n + 1 => relaxation rate (fun t => rate * steadySourceCounts rate n t) 0

/-- The zero-count member is the existing zero-input exponential decay. -/
public theorem steadySourceCounts_zero (rate t : ℝ) :
    steadySourceCounts rate 0 t = Real.exp (-rate * t) := by
  simpa [steadySourceCounts] using amount_bolus rate 1 t

/-- For a positive constant count rate `rate`, Bateman's equations have a unique solution on
nonnegative times: `W n t = (rate * t) ^ n / n! * exp (-rate * t)`. The functions are continuous at
zero; derivatives are required only at positive times. The recursive construction uses
`relaxation`, with the zero-count case identified by `amount_bolus`.

1. The constructed family solves the equations, and every solution agrees with it on `[0, ∞)`.
2. At each nonnegative time the total mass is one, and the mean and second centered moment
   both equal `rate * t`; all three series converge.
3. At positive mean `μ = rate * t`, adjacent masses have ratio `μ / n`. A noninteger mean has
   the unique mode `⌊μ⌋`; a positive integer mean `m` has exactly the two equal modes `m - 1`
   and `m`, strictly above all other masses.
4. For `K` independent, measurable natural-valued counts with this Poisson law on a probability
   space, the expected number equal to `n` is `K * (rate * t) ^ n / n! * exp (-rate * t)`.
   Measurability and the probability-space condition make the expectation precise.

The model assumes constant source activity and a detector that loses no counts. The historical
scintillation measurements are observations outside these conclusions.

Source: E. Rutherford, H. Geiger and H. Bateman, "The probability variations in the distribution
of α particles", including H. Bateman's appended note "On the probability distribution of
α particles", Philosophical Magazine, Series 6, 20 (1910), 698–707, especially pp. 704–707.
https://doi.org/10.1080/14786441008636955 -/
public theorem_wanted steadySource_poissonLaw {rate : ℝ} (hRate : 0 < rate) :
    let W := steadySourceCounts rate
    let IsBatemanSolution : (ℕ → ℝ → ℝ) → Prop := fun V =>
      (∀ n, ContinuousOn (V n) (Ici 0)) ∧
      (∀ t, 0 < t → HasDerivAt (V 0) (-rate * V 0 t) t) ∧
      (∀ n t, 0 < t → HasDerivAt (V (n + 1)) (rate * (V n t - V (n + 1) t)) t) ∧
      V 0 0 = 1 ∧ ∀ n, V (n + 1) 0 = 0
    (IsBatemanSolution W ∧
      (∀ n t, 0 ≤ t → W n t = (rate * t) ^ n / (n.factorial : ℝ) * Real.exp (-rate * t)) ∧
      (∀ V, IsBatemanSolution V → ∀ n t, 0 ≤ t → V n t = W n t)) ∧
    (∀ t, 0 ≤ t →
      HasSum (fun n : ℕ => W n t) 1 ∧
      HasSum (fun n : ℕ => (n : ℝ) * W n t) (rate * t) ∧
      HasSum (fun n : ℕ => ((n : ℝ) - rate * t) ^ 2 * W n t) (rate * t)) ∧
    (∀ t, 0 < rate * t →
      let μ := rate * t
      (∀ n : ℕ, 1 ≤ n → W n t / W (n - 1) t = μ / (n : ℝ)) ∧
      ((¬ ∃ m : ℕ, μ = (m : ℝ)) →
        ∀ n, n ≠ Nat.floor μ → W n t < W (Nat.floor μ) t) ∧
      (∀ m : ℕ, 0 < m → μ = (m : ℝ) →
        W (m - 1) t = W m t ∧
        ∀ n, n ≠ m - 1 → n ≠ m → W n t < W m t)) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (K : ℕ) (t : ℝ) (ht : 0 ≤ t) (X : Fin K → Ω → ℕ),
      (∀ i, Measurable (X i)) →
      (∀ i, HasLaw (X i) (poissonMeasure ⟨rate * t, mul_nonneg hRate.le ht⟩) P) →
      iIndepFun X P → ∀ n : ℕ,
        (∫ ω, (∑ i : Fin K, if X i ω = n then (1 : ℝ) else 0) ∂P) =
          (K : ℝ) * ((rate * t) ^ n / (n.factorial : ℝ) * Real.exp (-rate * t)))

end WantedExt.Physics
