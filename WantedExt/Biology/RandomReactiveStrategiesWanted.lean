/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.ReactiveDonationGame
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad

@[expose] public section

namespace WantedExt.Biology.RandomReactiveStrategiesWanted

open MeasureTheory Filter Matrix Topology
open scoped ENNReal
open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted
open Domains.Biology.Ecology.ReactiveDonationGame

/-- Uniform Lebesgue probability on the reactive-strategy square, with coordinates `(p, q)`.
Each restricted interval has length one, so no normalization factor is needed. -/
noncomputable def uniformReactiveStrategy : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))

instance instIsProbabilityMeasureUniformReactiveStrategy :
    IsProbabilityMeasure uniformReactiveStrategy := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  unfold uniformReactiveStrategy
  infer_instance

/-- Player 1's long-run cooperation probability against player 2 on contracting pairs.
The rational formula is extended to all real pairs by Lean's division convention; its values
on the exceptional noncontracting boundary do not affect expectations under the uniform law. -/
noncomputable def cooperationRate (s₁ s₂ : ℝ × ℝ) : ℝ :=
  (s₁.2 + (s₁.1 - s₁.2) * s₂.2) / (1 - (s₁.1 - s₁.2) * (s₂.1 - s₂.2))

/-- The cooperation formula agrees with the existing reactive-game limit from every initial
outcome distribution whenever the product of the two reactivities has absolute value below one. -/
theorem tendsto_cooperationRate (s₁ s₂ : ℝ × ℝ)
    (hs₁p : s₁.1 ∈ Set.Icc (0 : ℝ) 1) (hs₁q : s₁.2 ∈ Set.Icc (0 : ℝ) 1)
    (hs₂p : s₂.1 ∈ Set.Icc (0 : ℝ) 1) (hs₂q : s₂.2 ∈ Set.Icc (0 : ℝ) 1)
    (h : |(s₁.1 - s₁.2) * (s₂.1 - s₂.2)| < 1)
    (v₀ : Convexity.StdSimplex ℝ (Fin 4)) :
    let M := markovMatrix ![s₁.1, s₁.2, s₁.1, s₁.2] ![s₂.1, s₂.2, s₂.1, s₂.2]
    Tendsto (fun t : ℕ => (v₀.weights ᵥ* M ^ t) 0 + (v₀.weights ᵥ* M ^ t) 1)
      atTop (𝓝 (cooperationRate s₁ s₂)) := by
  exact ((tendsto_reactive_cooperation_and_payoff_of_abs_mul_lt_one
    ⟨s₁.1, hs₁p⟩ ⟨s₁.2, hs₁q⟩ ⟨s₂.1, hs₂p⟩ ⟨s₂.2, hs₂q⟩
    (b := 2) (c := 1) (by norm_num) (by norm_num) h).1 v₀).1

/-- Mean cooperation over the `N (N - 1)` ordered pairs of distinct players.
For `N < 2` the expression is zero; the population conclusion requires `2 ≤ N`. -/
noncomputable def populationCooperation (N : ℕ) (s : Fin N → ℝ × ℝ) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else cooperationRate (s i) (s j)) /
    ((N : ℝ) * (N - 1 : ℕ))

/-- One pairwise-comparison update: choose a focal player uniformly, then replace its strategy
by a uniform mutation with probability `u`, or by its conditional imitation law with probability
`1 - u`. At `u = 1` the imitation law is irrelevant. The zero-player law is zero. -/
noncomputable def pairwiseComparisonStep (N : ℕ) (u : Set.Icc (0 : ℝ) 1)
    (imitation : Fin N → (Fin N → ℝ × ℝ) → Measure (ℝ × ℝ))
    (s : Fin N → ℝ × ℝ) : Measure (Fin N → ℝ × ℝ) :=
  (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N,
    ((ENNReal.ofReal u.val • uniformReactiveStrategy +
      ENNReal.ofReal (1 - u.val) • imitation i s).map (fun t => Function.update s i t))

/-- **Random reactive strategies cooperate half the time.** For two independent strategies
uniformly distributed on `[0, 1]²`, the expected long-run cooperation probability is `1/2`.
Contraction holds almost surely, and `tendsto_cooperationRate` identifies the formula with the
long-run marginal independently of the initial outcome distribution. Integrability is included
in the conclusions so that the displayed real integrals are expectations.

Consequently, at full mutation (`u = 1`) in the pairwise comparison process, the product of `N`
uniform strategy laws is stationary under `pairwiseComparisonStep`, regardless of the conditional
imitation laws, and its expected pairwise-average cooperation is `1/2`. This is stated for `N ≥ 2`,
excluding self-pairs, as an expectation over populations; an individual finite sampled population
can have a different realized average. The conditional imitation laws are probability measures,
as in the source process; no measurability condition on them is needed at full mutation.

Source: J. Tkadlec, C. Hilbe, and M. A. Nowak, "Mutation enhances cooperation in direct
reciprocity", Proc. Natl. Acad. Sci. USA 120 (2023), e2221080120, Supplementary Note 2.
https://doi.org/10.1073/pnas.2221080120 -/
public theorem_wanted integral_cooperationRate_eq_half :
    (Integrable (fun s : (ℝ × ℝ) × (ℝ × ℝ) => cooperationRate s.1 s.2)
        (uniformReactiveStrategy.prod uniformReactiveStrategy) ∧
      (∫ s, cooperationRate s.1 s.2 ∂uniformReactiveStrategy.prod uniformReactiveStrategy) =
        (1 / 2 : ℝ)) ∧
    (∀ (N : ℕ) (_hN : 2 ≤ N) (u : Set.Icc (0 : ℝ) 1) (_hu : u.val = 1)
      (imitation : Fin N → (Fin N → ℝ × ℝ) → Measure (ℝ × ℝ))
      (_hImitation : ∀ i s, IsProbabilityMeasure (imitation i s)),
      let μ := Measure.pi (fun _ : Fin N => uniformReactiveStrategy)
      μ.bind (pairwiseComparisonStep N u imitation) = μ ∧
      Integrable (populationCooperation N) μ ∧
      (∫ s, populationCooperation N s ∂μ) = (1 / 2 : ℝ))

end WantedExt.Biology.RandomReactiveStrategiesWanted
