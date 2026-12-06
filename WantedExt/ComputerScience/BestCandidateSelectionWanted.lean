/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.HoeffdingBounded

@[expose] public section

namespace ComputerScience.BestCandidateSelection

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- **Selecting the best candidate by repeated trials.** For a finite nonempty family of
candidates with acceptance probabilities `p`, any empirical maximizer has true probability
at least the best probability minus `2 * ε`, except with probability at most `m * η`, provided
each estimate has error greater than `ε` with probability at most `η`. The failure event is
expressed by comparison with every candidate, equivalently comparison with their maximum.
No independence between candidates' estimates is required; ties may be broken arbitrarily.

For `t > 0` independent Bernoulli trials per candidate, each with mean `p i`, and estimates
equal to their empirical frequencies, Hoeffding gives `η = 2 * exp (-2 * t * ε ^ 2)` and hence
the selection failure bound `m * (2 * exp (-2 * t * ε ^ 2))`. Maximizing frequencies is the
same as maximizing success counts because every candidate has the same positive trial count.
Independence is required only within each candidate's trials. The probability space,
measurability, nonempty family, and nonnegative tolerance are explicit standard hypotheses.

Sources: O. Goldreich, *Computational Complexity: A Conceptual Perspective*, Cambridge
University Press (2008); R. Impagliazzo, “Hard-Core Distributions for Somewhat Hard Problems”,
Proceedings of FOCS (1995). The concentration refinement uses
`MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le`, the two-sided form
of `MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_ge_le`. -/
theorem_wanted selectBestCandidate {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    (p : Fin m → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (pHat : Fin m → Ω → ℝ) (h_meas : ∀ i, AEMeasurable (pHat i) μ)
    (selected : Ω → Fin m) (h_selected_meas : Measurable (fun ω => p (selected ω)))
    (h_max : ∀ ω i, pHat i ω ≤ pHat (selected ω) ω) (ε : ℝ) (hε : 0 ≤ ε) :
    (∀ (η : ℝ), 0 ≤ η →
      (∀ i, μ.real {ω | ε < |pHat i ω - p i|} ≤ η) →
      μ.real {ω | ∃ i, p (selected ω) < p i - 2 * ε} ≤ (m : ℝ) * η) ∧
    (∀ (t : ℕ), 0 < t → ∀ (Z : Fin m → Fin t → Ω → ℝ),
      (∀ i, iIndepFun (Z i) μ) →
      (∀ i j, AEMeasurable (Z i j) μ) →
      (∀ i j, ∀ᵐ ω ∂μ, Z i j ω = 0 ∨ Z i j ω = 1) →
      (∀ i j, μ[Z i j] = p i) →
      (∀ i ω, pHat i ω = (1 / t : ℝ) * ∑ j, Z i j ω) →
      (∀ i, μ.real {ω | ε < |pHat i ω - p i|} ≤
        2 * Real.exp (-2 * (t : ℝ) * ε ^ 2)) ∧
      μ.real {ω | ∃ i, p (selected ω) < p i - 2 * ε} ≤
        (m : ℝ) * (2 * Real.exp (-2 * (t : ℝ) * ε ^ 2)))

end ComputerScience.BestCandidateSelection

end
