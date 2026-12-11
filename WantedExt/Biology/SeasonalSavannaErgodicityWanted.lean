/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.SeasonalSavannaProcess
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Mean ergodicity for the seasonal savanna process

The Markov transition laws and the random limiting probability below refer to the same process,
interpolated from the joint holding-time and next-state kernel. The result is an unproved target.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set SeasonalSavanna
open scoped Topology ENNReal NNReal

namespace SeasonalSavanna

/-- For either the vegetation-only or vegetation–herbivore population, take the positive fixed
season lengths, positive growth and consumption rates, continuous strictly positive ignition rates
and continuous normalized nonnegative loss densities of `Model`; neither fire characteristic
depends on the herbivores. Assume the two uniform negative drift inequalities near woody and
grass extinction and the finite loss moment with the same two exponents in `(0,1]`, as specified
by `Model.persistent`. The two forward flows solve the corresponding ODEs starting at each state.

The holding time is censored at the season boundary, with integrated ignition hazard before it;
fire marks decrease vegetation only, while a season change preserves all populations. A Markov
kernel for this single step exists. For the long-time conclusions, assume separately that, from
every initial state, the jump times of the sequence obtained by restarting that kernel tend to
infinity almost surely. To apply the recurrence theorem, assume `HasRecurrenceCriterion` for
these same trajectory laws and transition kernels in a locally compact second-countable metric
Borel realization of the state. Paths must be càdlàg and strong Markov in their natural filtration.
The time-sampled transition kernel must dominate an everywhere nontrivial lower-semicontinuous
component (5.3). A nonnegative norm-like function in the extended generator domain must satisfy
the Foster–Lyapunov drift inequality (5.4) off and on a compact set. Finiteness of loss moments
at individual states is not assumed to establish either recurrence condition.

From each initial state the Cesàro transition probabilities of every Borel set converge to a
probability measure. A random probability measure on the same sample space has that mean and
integrates each bounded Borel real observable to its almost-sure time-average limit. With a
unique invariant probability, convergence is uniform over Borel sets and the almost-sure limit
is the integral against that unique probability. These are time averages, not convergence of
the unaveraged transition probabilities.

Sources: P. Klimasara and M. Tyran-Kamińska, *A Model of Seasonal Savanna Dynamics*, SIAM J.
Appl. Math. 83 (2023), 122–143, doi:10.1137/21M1461393; arXiv:2211.05859v1, (2.3)–(2.8),
(3.1)–(3.2), (4.2)–(4.10), Theorems 4.1, 5.1, 5.3 and Corollary 5.2. -/
theorem_wanted seasonal_meanErgodicity (m : Model) (b : Bool) (F : SeasonFlow m b)
    (hp : m.persistent) :
    (∃ Q : Kernel (State m b) (ℝ≥0 × State m b), IsMarkovKernel Q ∧ IsSeasonalStep F Q) ∧
    ∀ (Q : Kernel (State m b) (ℝ≥0 × State m b)) [IsMarkovKernel Q], IsSeasonalStep F Q →
      let P := jumpSequenceLaw Q
      let φ := trajectory F
      (∀ x, ∀ᵐ ω ∂P x, Tendsto (jumpTime ω) atTop atTop) →
      Measurable (Function.uncurry φ) ∧
      (∃ K : ℝ≥0 → Kernel (State m b) (State m b),
        (∀ t, IsMarkovKernel (K t)) ∧
        (∀ t x, K t x = (P x).map (fun ω => φ ω t)) ∧
        (∀ s t, K (s + t) = K t ∘ₖ K s) ∧
        ∀ {Y : Type} [MetricSpace Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
          [MeasurableSpace Y] [BorelSpace Y] (e : State m b ≃ᵐ Y),
        HasRecurrenceCriterion F Q K e →
        (∀ x, ∃ π : ProbabilityMeasure (State m b),
          ∃ R : (ℕ → ℝ≥0 × State m b) → ProbabilityMeasure (State m b), Measurable R ∧
          (∀ B, MeasurableSet B →
            Tendsto (fun T : ℝ => (∫ s in 0..T, (K s.toNNReal x).real B) / T)
              atTop (𝓝 ((π : Measure (State m b)).real B)) ∧
            (π : Measure (State m b)) B = ∫⁻ ω, (R ω : Measure (State m b)) B ∂P x) ∧
          (∀ f : State m b → ℝ, Measurable f → (∃ C, ∀ y, ‖f y‖ ≤ C) → ∀ᵐ ω ∂P x,
            Tendsto (fun T : ℝ => (∫ s in 0..T, f (φ ω s.toNNReal)) / T)
              atTop (𝓝 (∫ y, f y ∂(R ω : Measure (State m b)))))) ∧
        (∀ π : ProbabilityMeasure (State m b), (∀ t, (K t).Invariant π) →
          (∀ ρ : ProbabilityMeasure (State m b), (∀ t, (K t).Invariant ρ) → ρ = π) →
          ∀ x, (∀ ε > (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∀ B, MeasurableSet B →
            |(∫ s in 0..T, (K s.toNNReal x).real B) / T - (π : Measure (State m b)).real B| < ε) ∧
            ∀ f : State m b → ℝ, Measurable f → (∃ C, ∀ y, ‖f y‖ ≤ C) → ∀ᵐ ω ∂P x,
              Tendsto (fun T : ℝ => (∫ s in 0..T, f (φ ω s.toNNReal)) / T)
                atTop (𝓝 (∫ y, f y ∂(π : Measure (State m b))))))

end SeasonalSavanna
