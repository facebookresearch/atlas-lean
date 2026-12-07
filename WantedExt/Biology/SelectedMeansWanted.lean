/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import WantedExt.Biology.StatisticalGenetics.PearsonAitkenLawleySelectionWanted

@[expose] public section

namespace WantedExt.Biology.SelectedMeansWanted

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.StatisticalGenetics.PearsonAitkenLawleySelectionWanted
open scoped ENNReal BigOperators

/-- **Selected means follow the linear regression.** Let `μ` be a probability measure and
let the measurable vectors `X` and `E` be independent under `μ`, with every coordinate of `E`
integrable and of mean zero under `μ`. For the response `a + B X + E`, a measurable selection
density `w(X)` of integral one, and regressor coordinates integrable under
`selectedMeasure μ X w`, each selected response mean equals its intercept plus the regression
coefficients times the selected regressor means.

Source: A. C. Aitken, *Note on Selection from a Multivariate Normal Population*, Proceedings of
the Edinburgh Mathematical Society, Series II, 4(2) (1935), 106–110, p. 109, equation (5).
The paper was received and read in 1934. -/
public theorem_wanted integral_response_selected_eq {Ω : Type*} [MeasurableSpace Ω]
    {p q : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : Fin q → ℝ) (B : Matrix (Fin q) (Fin p) ℝ)
    (X : Ω → Fin p → ℝ) (E : Ω → Fin q → ℝ) (w : (Fin p → ℝ) → ℝ≥0∞)
    (hX : Measurable X) (hE : Measurable E) (hind : IndepFun X E μ)
    (hEint : ∀ j, Integrable (fun ω => E ω j) μ)
    (hEzero : ∀ j, ∫ ω, E ω j ∂μ = 0)
    (hw : Measurable w) (hnorm : ∫⁻ ω, w (X ω) ∂μ = 1)
    (hXint : ∀ k, Integrable (fun ω => X ω k) (selectedMeasure μ X w)) :
    ∀ j : Fin q, (∫ ω, response a B X E ω j ∂selectedMeasure μ X w) =
      a j + ∑ k : Fin p, B j k * ∫ ω, X ω k ∂selectedMeasure μ X w

end WantedExt.Biology.SelectedMeansWanted
