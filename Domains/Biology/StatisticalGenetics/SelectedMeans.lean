/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Domains.Biology.StatisticalGenetics.PearsonAitkenLawleySelectionDefs

import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Selected means under linear regression selection

For a probability measure `μ`, the linear response `Y = a + B X + E` with measurable
regressors `X` and measurable residual `E` independent under `μ`, every residual coordinate
integrable with `μ`-mean zero, and regressor coordinates integrable under the selected
measure, selection on `X` through a measurable density `w(X)` with `∫⁻ w(X) dμ = 1`
preserves the residual law, so each selected response mean is its intercept plus the
regression coefficients times the selected regressor means. The proof shows the
selected measure is a probability measure, transfers residual integrability and the
zero-mean hypothesis from `μ` through the equality of the pushed-forward residual laws,
expands each response coordinate, and integrates the intercept, the regression sum, and the
residual term by term.

## Main results

* `WantedExt.Biology.SelectedMeansWanted.integral_response_selected_eq`: selected response
  means follow the linear regression.

## References

* A. C. Aitken, *Note on Selection from a Multivariate Normal Population*, Proceedings of the
  Edinburgh Mathematical Society, Series II, 4(2) (1935), 106–110, p. 109, equation (5).
  https://doi.org/10.1017/S0013091500008063. The paper was received and read in 1934.
-/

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

Gaussian case: A. C. Aitken, *Note on Selection from a Multivariate Normal Population*,
Proceedings of the Edinburgh Mathematical Society, Series II, 4(2) (1935), 106–110, p. 109,
equation (5). The independent-residual formula for a general normalized selection density is
derived here without assuming joint normality. -/
public theorem integral_response_selected_eq {Ω : Type*} [MeasurableSpace Ω]
    {p q : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : Fin q → ℝ) (B : Matrix (Fin q) (Fin p) ℝ)
    (X : Ω → Fin p → ℝ) (E : Ω → Fin q → ℝ) (w : (Fin p → ℝ) → ℝ≥0∞)
    (hX : Measurable X) (hE : Measurable E) (hind : IndepFun X E μ)
    (hEint : ∀ j, Integrable (fun ω => E ω j) μ)
    (hEzero : ∀ j, ∫ ω, E ω j ∂μ = 0)
    (hw : Measurable w) (hnorm : ∫⁻ ω, w (X ω) ∂μ = 1)
    (hXint : ∀ k, Integrable (fun ω => X ω k) (selectedMeasure μ X w)) :
    ∀ j : Fin q, (∫ ω, response a B X E ω j ∂selectedMeasure μ X w) =
      a j + ∑ k : Fin p, B j k * ∫ ω, X ω k ∂selectedMeasure μ X w := by
  intro j
  have hνuniv : (selectedMeasure μ X w) Set.univ = 1 := by
    simpa [selectedMeasure, withDensity_apply _ MeasurableSet.univ] using hnorm
  have : IsProbabilityMeasure (selectedMeasure μ X w) := ⟨hνuniv⟩
  have hmap : (selectedMeasure μ X w).map E = μ.map E :=
    (indepFun_and_map_residual_selected μ X E w hX hE hw hind hnorm).2
  have hEj : Measurable (fun e : Fin q → ℝ => e j) := measurable_pi_apply j
  have hE_aem_μ : AEMeasurable E μ := hE.aemeasurable
  have hE_aesm_μ : AEStronglyMeasurable (fun e : Fin q → ℝ => e j) (μ.map E) :=
    hEj.aestronglyMeasurable
  have hEmap_int : Integrable (fun e : Fin q → ℝ => e j) (μ.map E) := by
    rw [integrable_map_measure hE_aesm_μ hE_aem_μ]
    simpa [Function.comp_def] using hEint j
  have hEmap_int_ν : Integrable (fun e : Fin q → ℝ => e j) ((selectedMeasure μ X w).map E) := by
    rw [hmap]
    exact hEmap_int
  have hE_aem_ν : AEMeasurable E (selectedMeasure μ X w) := hE.aemeasurable
  have hE_aesm_ν :
      AEStronglyMeasurable (fun e : Fin q → ℝ => e j) ((selectedMeasure μ X w).map E) :=
    hEj.aestronglyMeasurable
  have hEν_int : Integrable (fun ω => E ω j) (selectedMeasure μ X w) := by
    have h := (integrable_map_measure hE_aesm_ν hE_aem_ν).mp hEmap_int_ν
    simpa [Function.comp_def] using h
  have hEν_zero : ∫ ω, E ω j ∂(selectedMeasure μ X w) = 0 := by
    have h1 := integral_map hE_aem_ν hE_aesm_ν
    have h2 := integral_map hE_aem_μ hE_aesm_μ
    rw [← h1, hmap, h2]
    exact hEzero j
  have hresp : ∀ ω, response a B X E ω j = (a j + ∑ k, B j k * X ω k) + E ω j := by
    intro ω
    simp [response, Pi.add_apply, Matrix.mulVec_apply_eq_sum]
  have hconst : Integrable (fun _ : Ω => a j) (selectedMeasure μ X w) := integrable_const _
  have hsum : Integrable (fun ω => ∑ k : Fin p, B j k * X ω k) (selectedMeasure μ X w) := by
    have h : ∀ k ∈ Finset.univ, Integrable (fun ω => B j k * X ω k) (selectedMeasure μ X w) :=
      fun k _ => (hXint k).const_mul (B j k)
    have h2 := integrable_finsetSum Finset.univ h
    simpa using h2
  have hleft : Integrable (fun ω => a j + ∑ k : Fin p, B j k * X ω k) (selectedMeasure μ X w) :=
    hconst.add hsum
  have hreal : (selectedMeasure μ X w).real Set.univ = 1 := by
    simp [Measure.real, hνuniv]
  have hconst_int : (∫ _ : Ω, a j ∂(selectedMeasure μ X w)) = a j := by
    simp [integral_const, hreal]
  have hsum_int : (∫ ω, ∑ k : Fin p, B j k * X ω k ∂(selectedMeasure μ X w))
      = ∑ k : Fin p, B j k * ∫ ω, X ω k ∂(selectedMeasure μ X w) := by
    have h : ∀ k ∈ Finset.univ, Integrable (fun ω => B j k * X ω k) (selectedMeasure μ X w) :=
      fun k _ => (hXint k).const_mul (B j k)
    have h2 := integral_finsetSum Finset.univ h
    simpa [integral_const_mul] using h2
  simp only [hresp]
  rw [integral_add hleft hEν_int, integral_add hconst hsum, hconst_int, hsum_int, hEν_zero,
    add_zero]

end WantedExt.Biology.SelectedMeansWanted
