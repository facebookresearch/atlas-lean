/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.NeymanPearson
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

namespace MathlibExt.Probability.Statistics.Tradeoff

open MeasureTheory

/-- Type I error: the probability of rejecting the null distribution `P`. -/
noncomputable def typeIError {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (φ : Ω → Set.Icc (0 : ℝ) 1) : ℝ :=
  ∫ x, (φ x).val ∂P

/-- Type II error: the probability of accepting under the alternative distribution `Q`. -/
noncomputable def typeIIError {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (φ : Ω → Set.Icc (0 : ℝ) 1) : ℝ :=
  1 - ∫ x, (φ x).val ∂Q

/-- The least type II error among measurable randomized tests of type I error at most `α`.
The domain is `[0,1]`. Its ordinary function order is pointwise: `g ≤ f` means
`g α ≤ f α` at every level, so larger trade-off functions mean harder discrimination.

Source: Dong, Roth and Su, *Gaussian Differential Privacy*, Definition 2.1,
JRSS Series B 84 (2022), arXiv:1905.02383. -/
noncomputable def tradeoff {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) (α : Set.Icc (0 : ℝ) 1) : ℝ :=
  sInf {β : ℝ | ∃ φ : Ω → Set.Icc (0 : ℝ) 1,
    Measurable φ ∧ typeIError P φ ≤ α.val ∧ typeIIError Q φ = β}

/-- **Likelihood-ratio attainment of the trade-off function.** For probability measures on
any common measurable space, take measurable, nonnegative, integrable real densities with
respect to `P + Q`. At every positive level in `[0,1]`, a finite nonnegative threshold and
constant randomization on the equality set give a measurable test of exactly that size,
attaining the trade-off infimum and maximizing power among tests of no greater size.
At level one the threshold is zero, randomization is one, and the test always rejects.
At level zero the infinite-threshold test is the indicator of `{p = 0 < q}`; it has size zero
and attains the infimum. Every measurable size-zero test vanishes almost everywhere on
`{p > 0}`. No finite threshold is required at zero. Equal distributions have trade-off
`1 - α`.

The density conditions expose the real-density interface of
`NeymanPearson.neyman_pearson_dominated_two_simple`, the prerequisite for optimality;
they are conclusions, not extra assumptions on the probability measures.

Source: J. Dong, A. Roth and W. J. Su, *Gaussian Differential Privacy*, Definition 2.1
and its Neyman–Pearson characterization, JRSS Series B 84 (2022), arXiv:1905.02383. -/
theorem_wanted tradeoff_likelihood_ratio_attainment
    {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (∃ p q : Ω → ℝ,
      Measurable p ∧ Measurable q ∧
      (∀ x, 0 ≤ p x) ∧ (∀ x, 0 ≤ q x) ∧
      Integrable p (P + Q) ∧ Integrable q (P + Q) ∧
      P = (P + Q).withDensity (fun x => ENNReal.ofReal (p x)) ∧
      Q = (P + Q).withDensity (fun x => ENNReal.ofReal (q x)) ∧
      (∀ α : Set.Icc (0 : ℝ) 1, 0 < α.val →
        ∃ (k : ℝ) (r : Set.Icc (0 : ℝ) 1) (φstar : Ω → Set.Icc (0 : ℝ) 1),
          0 ≤ k ∧ Measurable φstar ∧
          (∀ x, k * p x < q x → (φstar x).val = 1) ∧
          (∀ x, q x < k * p x → (φstar x).val = 0) ∧
          (∀ x, q x = k * p x → (φstar x).val = r.val) ∧
          typeIError P φstar = α.val ∧
          typeIIError Q φstar = tradeoff P Q α ∧
          (∀ φ : Ω → Set.Icc (0 : ℝ) 1, Measurable φ →
            typeIError P φ ≤ α.val → typeIIError Q φstar ≤ typeIIError Q φ) ∧
          (α.val = 1 → k = 0 ∧ r.val = 1 ∧ ∀ x, (φstar x).val = 1)) ∧
      (∃ φzero : Ω → Set.Icc (0 : ℝ) 1,
        Measurable φzero ∧
        (∀ x, (φzero x).val =
          Set.indicator {y | p y = 0 ∧ 0 < q y} (fun _ => (1 : ℝ)) x) ∧
        typeIError P φzero = 0 ∧
        typeIIError Q φzero = tradeoff P Q ⟨0, by norm_num⟩) ∧
      (∀ φ : Ω → Set.Icc (0 : ℝ) 1, Measurable φ → typeIError P φ = 0 →
        ∀ᵐ x ∂(P + Q), 0 < p x → (φ x).val = 0)) ∧
    (∀ α : Set.Icc (0 : ℝ) 1, tradeoff P P α = 1 - α.val)

end MathlibExt.Probability.Statistics.Tradeoff

end
