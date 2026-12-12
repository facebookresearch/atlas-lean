/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic

/-! # Concave ROC curves and monotone predictive values -/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConcaveROCMonotonePredictiveValuesWanted

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

/-- **Concave ROC curves and monotone predictive values, as a statement.** Let `D` be the
disease event, of prevalence `p = P(D) ∈ (0, 1)`, and let `X` be a real biomarker with a
continuous distribution (no atoms). Let `R` be a version of the risk function
`R(x) = P(D | X = x)`: it integrates over `X ∈ B` to `P(D ∩ {X ∈ B})` for every measurable
`B`, and it is strictly increasing. A test with cut-off `c` is positive when `X > c`, with
sensitivity `Se c = P(X > c | D)`, specificity `Sp c = P(X ≤ c | Dᶜ)`, `PPV c = P(D | X > c)` and
`NPV c = P(Dᶜ | X ≤ c)`.

First, the ROC curve `c ↦ (1 - Sp c, Se c)`, from `(0, 0)` to `(1, 1)`, is concave: it is the
graph of a concave function `h` on `[0, 1]` with `h 0 = 0` and `h 1 = 1`. Hence `1 - Sp c ≤ Se c`
at every cut-off, and at every cut-off with `0 < P(X > c) < 1` (where both `PPV` and `NPV` are
defined) `PPV c ≥ p` and `NPV c ≥ 1 - p`, each equality holding exactly when the test result
`{X > c}` is independent of `D`; the same holds for `Se c = 1 - Sp c`.

Second, over the cut-offs with `0 < P(X > c) < 1`, sensitivity and specificity move in opposite
directions, `PPV` decreases as `Se` increases and `NPV` decreases as `Sp` increases. Consequently
`PPV` and `Sp` move together, as do `NPV` and `Se`. Here "moves" is read strictly: for two such
cut-offs, `Se` is smaller at one than at the other exactly when `Sp` is larger there, and a
strictly smaller `Se` goes with a strictly larger `PPV`, and a strictly smaller `Sp` with a
strictly larger `NPV`.

Where nobody tests positive or everybody does, `PPV` or `NPV` is a conditional probability given
a null event and is undefined, so the predictive-value claims are restricted to cut-offs with
`0 < P(X > c) < 1`.

The source's continuity assumption on `X` is read as `NoAtoms`, and its risk function as the
version `R` of the conditional probability that the hypothesis `hR` defines. The source assumes
`Se > 0` and `Sp > 0` throughout; the statement does not assume them. For a general test, the
source states that the result is independent of disease if and only if `Se - (1 - Sp) = 0`, and
that `PPV = p` and `NPV = 1 - p` in that case; the converse directions for `PPV` and `NPV`, and
the strict forms of the monotonicity claims, are the page's reading, and the source does not
state them.

Source: H. Wang, B. Wang, X. Zhang and C. Feng, "Relations among sensitivity, specificity and
predictive values of medical tests based on biomarkers", General Psychiatry 34 (2021), e100453,
Assumptions 1–2, Theorems 1–2 and Table 1, https://doi.org/10.1136/gpsych-2020-100453
(PMC7949469). -/
public theorem_wanted concaveROC_monotonePredictiveValues {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Set Ω) (hD : MeasurableSet D)
    (hp₀ : 0 < P.real D) (hp₁ : P.real D < 1)
    (X : Ω → ℝ) (hX : Measurable X) (hXc : NoAtoms (P.map X))
    (R : ℝ → ℝ) (hR : ∀ B : Set ℝ, MeasurableSet B →
      P.real (D ∩ X ⁻¹' B) = ∫ ω in X ⁻¹' B, R (X ω) ∂P)
    (hRmono : StrictMono R) :
    let p : ℝ := P.real D
    let T : ℝ → Set Ω := fun c => {ω | c < X ω}
    let Se : ℝ → ℝ := fun c => (P[|D]).real (T c)
    let Sp : ℝ → ℝ := fun c => (P[|Dᶜ]).real (T c)ᶜ
    let PPV : ℝ → ℝ := fun c => (P[|T c]).real D
    let NPV : ℝ → ℝ := fun c => (P[|(T c)ᶜ]).real Dᶜ
    (∃ h : ℝ → ℝ, ConcaveOn ℝ (Icc 0 1) h ∧ h 0 = 0 ∧ h 1 = 1 ∧
      ∀ c : ℝ, h (1 - Sp c) = Se c) ∧
    (∀ c : ℝ, 1 - Sp c ≤ Se c) ∧
    (∀ c : ℝ, 0 < P.real (T c) → P.real (T c) < 1 →
      p ≤ PPV c ∧ 1 - p ≤ NPV c ∧
      (Se c = 1 - Sp c ↔ IndepSet D (T c) P) ∧
      (PPV c = p ↔ IndepSet D (T c) P) ∧
      (NPV c = 1 - p ↔ IndepSet D (T c) P)) ∧
    (∀ c₁ c₂ : ℝ, 0 < P.real (T c₁) → P.real (T c₁) < 1 →
      0 < P.real (T c₂) → P.real (T c₂) < 1 →
      (Se c₁ < Se c₂ ↔ Sp c₂ < Sp c₁) ∧
      (Se c₁ < Se c₂ → PPV c₂ < PPV c₁) ∧
      (Sp c₁ < Sp c₂ → NPV c₂ < NPV c₁) ∧
      (Sp c₁ < Sp c₂ → PPV c₁ < PPV c₂) ∧
      (Se c₁ < Se c₂ → NPV c₁ < NPV c₂))

end WantedExt.Biology.Epidemiology.ConcaveROCMonotonePredictiveValuesWanted
