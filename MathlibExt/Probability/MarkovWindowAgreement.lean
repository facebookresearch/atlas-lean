/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Agreement of two finite-state windows

The two sequences live on separate sample spaces. Agreement is measured under the product of
their measures. When both measures are probability measures, the product law supplies the
independent joint law without a separate independence hypothesis.
-/

@[expose] public section

namespace MathlibExt.Probability.MarkovWordCollision

open MeasureTheory

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {M : ℕ}

/-- The real-valued mass under the product measure `μ.prod ν` of agreement of `k` consecutive
letters, starting at time `s` in `X` and time `t` in `Y`. The first compared letters are `X s` and
`Y t`; there are no comparisons for `k = 0`. For general measures this is `Measure.real` of the
agreement set, which sends infinite mass to zero. When both measures are probability measures
and the compared coordinates are measurable, it is the probability of the agreement event.

Source: R. Arratia and M. S. Waterman, *An Erdős–Rényi law with shifts*, Advances in Mathematics
55 (1985), 13–23, Theorem 3 and equation (9), <https://doi.org/10.1016/0001-8708(85)90003-9>. -/
public noncomputable def windowAgreementProbability (μ : Measure Ω) (ν : Measure Ξ)
    (X : ℕ → Ω → Fin (M + 1)) (Y : ℕ → Ξ → Fin (M + 1)) (s t k : ℕ) : ℝ :=
  (μ.prod ν).real {ω | ∀ j < k, X (s + j) ω.1 = Y (t + j) ω.2}

/-- Under probability measures `μ` and `ν`, empty windows agree with probability one,
independently of their starting times. No coordinate measurability is needed for an empty window. -/
public theorem windowAgreementProbability_zero (μ : Measure Ω) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : ℕ → Ω → Fin (M + 1)) (Y : ℕ → Ξ → Fin (M + 1)) (s t : ℕ) :
    windowAgreementProbability μ ν X Y s t 0 = 1 := by
  have hevent : {ω : Ω × Ξ | ∀ j < (0 : ℕ), X (s + j) ω.1 = Y (t + j) ω.2} = Set.univ := by
    ext ω
    simp
  rw [windowAgreementProbability, hevent]
  simp [measureReal_def]

/-- For a one-letter window, only the two letters at the specified starting times are compared. -/
public theorem windowAgreementProbability_one (μ : Measure Ω) (ν : Measure Ξ)
    (X : ℕ → Ω → Fin (M + 1)) (Y : ℕ → Ξ → Fin (M + 1)) (s t : ℕ) :
    windowAgreementProbability μ ν X Y s t 1 = (μ.prod ν).real {ω | X s ω.1 = Y t ω.2} := by
  have hevent : {ω : Ω × Ξ | ∀ j < (1 : ℕ), X (s + j) ω.1 = Y (t + j) ω.2} =
      {ω | X s ω.1 = Y t ω.2} := by
    ext ω
    constructor
    · intro h
      have hzero := h 0 Nat.zero_lt_one
      simpa only [Nat.add_zero] using hzero
    · intro h j hj
      have hz : j = 0 := Nat.lt_one_iff.mp hj
      simpa only [hz, Nat.add_zero] using h
  rw [windowAgreementProbability, hevent]

end MathlibExt.Probability.MarkovWordCollision
