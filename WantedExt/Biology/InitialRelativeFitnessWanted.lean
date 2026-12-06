/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.Logistic
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace WantedExt.Biology.InitialRelativeFitnessWanted

open MathlibExt.Biology.Dynamics.Logistic

/-- The log-odds slope between two sampling times, measured in generations. -/
noncomputable def twoTimeRelativeFitness (f : ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  (Real.log (f t₂ / (1 - f t₂)) - Real.log (f t₁ / (1 - f t₁))) / (t₂ - t₁)

/-- Consecutive samples qualify when the first frequency is positive and the second exceeds
one tenth. -/
def QualifyingInitialFitnessPair (f : ℝ → ℝ) (sample : ℕ → ℝ) (n : ℕ) : Prop :=
  0 < f (sample n) ∧ (1 : ℝ) / 10 < f (sample (n + 1))

/-- The first qualifying pair's index, provided a qualifying pair exists. -/
noncomputable def initialFitnessIndex (f : ℝ → ℝ) (sample : ℕ → ℝ)
    (hex : ∃ n, QualifyingInitialFitnessPair f sample n) : ℕ := by
  classical
  exact Nat.find hex

/-- Initial relative fitness is the log-odds slope of the first qualifying consecutive pair. -/
noncomputable def initialRelativeFitness (f : ℝ → ℝ) (sample : ℕ → ℝ)
    (hex : ∃ n, QualifyingInitialFitnessPair f sample n) : ℝ :=
  let n := initialFitnessIndex f sample hex
  twoTimeRelativeFitness f (sample n) (sample (n + 1))

/-- **Initial relative fitness from an allele-frequency trajectory.** In an asexual population,
assume the mutation-carrying lineage has constant Malthusian advantage `s` over the current
population mean during the early interval `[a, b]`, while its effect on that mean is negligible.
The model is the logistic equation `f' = s f (1 - f)`, with time in generations. Continuity on
the closed interval, differentiability in its interior, and frequencies strictly between zero
and one throughout the interval make the trajectory formulation precise.

The trajectory is the existing logistic solution with carrying capacity one, its logit is
linear, and the two-time log-odds slope recovers `s`. For strictly ordered samples, the least
index satisfying positive first frequency and second frequency strictly greater than `0.1`
selects the initial relative fitness, whenever such a pair exists and lies in the modeled
interval.

Here `s` is the advantage of the whole genetic background carrying the mutation. Thus both a
neutral mutation on a background with advantage `3 / 100` and a mutation providing that
advantage on a neutral background have the same estimate `3 / 100`. The model and recovery
claim are local to `[a, b]`; a rising population mean as other lineages sweep can change the
relative advantage outside this early interval.

Source: G. I. Lang et al., “Pervasive genetic hitchhiking and clonal interference in forty
evolving yeast populations”, Nature (2013), Methods, “Estimating the initial relative fitness
of mutations”, https://doi.org/10.1038/nature12344. -/
theorem_wanted initial_relative_fitness_from_allele_frequency_trajectory
    (f : ℝ → ℝ) (a b s : ℝ) (hab : a < b)
    (hfreq : ∀ t ∈ Set.Icc a b, 0 < f t ∧ f t < 1)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hmodel : ∀ t ∈ Set.Ioo a b, HasDerivAt f (s * f t * (1 - f t)) t) :
    (∀ t ∈ Set.Icc a b,
      f t = logistic s 1 (f a) (t - a) ∧
      Real.log (f t / (1 - f t)) = Real.log (f a / (1 - f a)) + s * (t - a)) ∧
    (∀ (t₁ t₂ : ℝ), a ≤ t₁ → t₁ < t₂ → t₂ ≤ b →
      twoTimeRelativeFitness f t₁ t₂ = s) ∧
    (∀ (sample : ℕ → ℝ), StrictMono sample →
      ∀ (hex : ∃ n, QualifyingInitialFitnessPair f sample n),
        let n := initialFitnessIndex f sample hex
        QualifyingInitialFitnessPair f sample n ∧
        (∀ m < n, ¬ QualifyingInitialFitnessPair f sample m) ∧
        (a ≤ sample n → sample (n + 1) ≤ b → initialRelativeFitness f sample hex = s))

end WantedExt.Biology.InitialRelativeFitnessWanted
