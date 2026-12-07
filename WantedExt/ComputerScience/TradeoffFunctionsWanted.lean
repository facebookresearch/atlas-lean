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

/-- For a measure `P` and a test `φ : Ω → [0, 1]`, the type I error `∫ φ ∂P`. When `P` is a
probability measure this is the probability of rejecting the null distribution `P`.

Source: J. Dong, A. Roth and W. J. Su, *Gaussian Differential Privacy*, Section 2.1,
JRSS Series B 84 (2022), arXiv:1905.02383. -/
noncomputable def typeIError {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (φ : Ω → Set.Icc (0 : ℝ) 1) : ℝ :=
  ∫ x, (φ x).val ∂P

/-- For a measure `Q` and a test `φ : Ω → [0, 1]`, the type II error `1 - ∫ φ ∂Q`. When `Q` is
a probability measure this is the probability of accepting under the alternative `Q`.

Source: J. Dong, A. Roth and W. J. Su, *Gaussian Differential Privacy*, Section 2.1,
JRSS Series B 84 (2022), arXiv:1905.02383. -/
noncomputable def typeIIError {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (φ : Ω → Set.Icc (0 : ℝ) 1) : ℝ :=
  1 - ∫ x, (φ x).val ∂Q

/-- The trade-off function: for `α ∈ [0, 1]`, the real infimum of the type II errors
`1 - ∫ φ ∂Q` over measurable tests `φ : Ω → [0, 1]` with type I error `∫ φ ∂P ≤ α`. For
probability measures `P` and `Q` this is the trade-off function `T(P, Q)` of the source. Its
ordinary function order is pointwise: `g ≤ f` means `g α ≤ f α` at every level, so larger
trade-off functions mean harder discrimination.

Source: Dong, Roth and Su, *Gaussian Differential Privacy*, Definition 2.1,
JRSS Series B 84 (2022), arXiv:1905.02383. -/
noncomputable def tradeoff {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) (α : Set.Icc (0 : ℝ) 1) : ℝ :=
  sInf {β : ℝ | ∃ φ : Ω → Set.Icc (0 : ℝ) 1,
    Measurable φ ∧ typeIError P φ ≤ α.val ∧ typeIIError Q φ = β}

-- The optimality step is `NeymanPearson.neyman_pearson_dominated_two_simple`.
/-- **Likelihood-ratio attainment of the trade-off function.** Let `P` and `Q` be probability
measures on a common measurable space, and let `p` and `q` be measurable, nonnegative real
densities of `P` and `Q` with respect to `P + Q`. At every positive level `α ∈ [0, 1]`, a finite
nonnegative threshold `k` and constant randomization `r` on the equality set `{q = k p}` give a
measurable test of size exactly `α` that attains the trade-off infimum and maximizes power among
tests of no greater size. At level one the threshold is zero, the randomization is one, and the
test always rejects. At level zero the indicator of `{p = 0 < q}`, the infinite-threshold test,
has size zero and attains the infimum; no finite threshold is required there.

Source: J. Dong, A. Roth and W. J. Su, *Gaussian Differential Privacy*, the remark after
Definition 2.1 and Theorem A.1 (Neyman–Pearson), JRSS Series B 84 (2022), arXiv:1905.02383. The
source does not prove that a finite threshold suffices at positive levels. -/
theorem_wanted tradeoff_likelihood_ratio_attainment
    {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (p q : Ω → ℝ)
    (_hp : Measurable p) (_hq : Measurable q) (_hp0 : ∀ x, 0 ≤ p x) (_hq0 : ∀ x, 0 ≤ q x)
    (_hP : P = (P + Q).withDensity (fun x => ENNReal.ofReal (p x)))
    (_hQ : Q = (P + Q).withDensity (fun x => ENNReal.ofReal (q x))) :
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
      typeIIError Q φzero = tradeoff P Q ⟨0, by norm_num⟩)

/-- **Size-zero tests vanish where the null density is positive.** Let `P` be a probability
measure, `Q` a measure, and `p` a measurable, nonnegative real density of `P` with respect to
`P + Q`. Every measurable test `φ : Ω → [0, 1]` of type I error zero vanishes `(P + Q)`-almost
everywhere on `{p > 0}`.

Source: J. Dong, A. Roth and W. J. Su, *Gaussian Differential Privacy*, JRSS Series B 84 (2022),
arXiv:1905.02383. The source does not prove this. -/
theorem_wanted typeIError_eq_zero_ae_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] (p : Ω → ℝ)
    (_hp : Measurable p) (_hp0 : ∀ x, 0 ≤ p x)
    (_hP : P = (P + Q).withDensity (fun x => ENNReal.ofReal (p x)))
    (φ : Ω → Set.Icc (0 : ℝ) 1) (_hφ : Measurable φ) (_h0 : typeIError P φ = 0) :
    ∀ᵐ x ∂(P + Q), 0 < p x → (φ x).val = 0

/-- **Trade-off function of equal distributions.** For a probability measure `P` and every level
`α ∈ [0, 1]`, `T(P, P)(α) = 1 - α`.

Source: J. Dong, A. Roth and W. J. Su, *Gaussian Differential Privacy*, Section 3.1,
JRSS Series B 84 (2022), arXiv:1905.02383. -/
theorem_wanted tradeoff_self {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (α : Set.Icc (0 : ℝ) 1) :
    tradeoff P P α = 1 - α.val

end MathlibExt.Probability.Statistics.Tradeoff

end
