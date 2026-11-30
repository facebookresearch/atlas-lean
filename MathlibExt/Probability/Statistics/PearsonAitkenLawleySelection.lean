/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Selection preserves an independent residual

For measurable vectors `X` and `E` that are independent under a probability measure `μ`,
a measurable nonnegative density `w(X)` of integral one preserves both independence and
the law of `E`. This is the measure-theoretic step behind selection on the regressors:
no Gaussian assumption is needed once the residual is independent of the regressors.

## References

* D. N. Lawley, “IV.—A Note on Karl Pearson's Selection Formulæ”, Proceedings of the
  Royal Society of Edinburgh Section A: Mathematics 62(1) (1944), 28–30, p. 28.
  https://doi.org/10.1017/S0080454100006385
* A. C. Aitken, “Note on Selection from a Multivariate Normal Population”, Proceedings of the
  Edinburgh Mathematical Society 4(2) (1935), 106–110, pp. 108–109, equations (4)–(6).
  https://doi.org/10.1017/S0013091500008063

Aitken's Gaussian calculation separates the term affected by selection from the residual
term. The result here isolates the general reweighting argument, rather than formalizing
those numbered mean and covariance formulas.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.PearsonAitkenLawleySelectionWanted

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}

/-- The selected population: `μ` reweighted by the selection density `w`, evaluated at the
selected-on vector `X`. -/
noncomputable def selectedMeasure (μ : Measure Ω) (X : Ω → Fin p → ℝ)
    (w : (Fin p → ℝ) → ℝ≥0∞) : Measure Ω :=
  μ.withDensity fun ω => w (X ω)

/-- **Mass of a measurable set after selection.** The selected measure of a measurable set `s`
is the integral of the density `w(X)` over `s` with respect to the original measure `μ`. -/
theorem selectedMeasure_apply (μ : Measure Ω) (X : Ω → Fin p → ℝ)
    (w : (Fin p → ℝ) → ℝ≥0∞) {s : Set Ω} (hs : MeasurableSet s) :
    selectedMeasure μ X w s = ∫⁻ ω in s, w (X ω) ∂μ :=
  withDensity_apply _ hs

/-- **Selection on `X` preserves the residual** (Lawley 1943; Aitken 1934, p. 108). Let `μ` be a
probability measure on `Ω`, let `X : Ω → ℝ^p` and `E : Ω → ℝ^q` be measurable and independent
under `μ`, and let the selection density `w : ℝ^p → [0, ∞]` be measurable with
`∫⁻ w(X) dμ = 1`. Then under the selected measure `ν = w(X) · μ` the residual `E` is still
independent of `X`, and its law under `ν` equals its law under `μ`.

Source: Lawley (1943); Aitken (1934), p. 108. -/
theorem indepFun_and_map_residual_selected (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Fin p → ℝ) (E : Ω → Fin q → ℝ) (w : (Fin p → ℝ) → ℝ≥0∞)
    (hX : Measurable X) (hE : Measurable E) (hw : Measurable w) (hind : IndepFun X E μ)
    (hnorm : ∫⁻ ω, w (X ω) ∂μ = 1) :
    IndepFun X E (selectedMeasure μ X w) ∧ (selectedMeasure μ X w).map E = μ.map E := by
  classical
  let ν := selectedMeasure μ X w
  have hν : ν univ = 1 := by
    simpa [ν, selectedMeasure, withDensity_apply _ MeasurableSet.univ] using hnorm
  have hrect (s : Set (Fin p → ℝ)) (t : Set (Fin q → ℝ))
      (hs : MeasurableSet s) (ht : MeasurableSet t) :
      ν (X ⁻¹' s ∩ E ⁻¹' t) = ν (X ⁻¹' s) * μ (E ⁻¹' t) := by
    have hsX := hX hs
    have htE := hE ht
    have hf : Measurable (s.indicator w) := hw.indicator hs
    have hg : Measurable (t.indicator (fun _ ↦ (1 : ℝ≥0∞))) := measurable_const.indicator ht
    calc
      ν (X ⁻¹' s ∩ E ⁻¹' t) =
          ∫⁻ ω, (s.indicator w (X ω)) * t.indicator (fun _ ↦ 1) (E ω) ∂μ := by
        dsimp only [ν, selectedMeasure]
        rw [withDensity_apply _ (hsX.inter htE), ← lintegral_indicator (hsX.inter htE)]
        apply lintegral_congr
        intro ω
        by_cases hxs : X ω ∈ s <;> by_cases het : E ω ∈ t <;>
          simp [hxs, het]
      _ = (∫⁻ ω, s.indicator w (X ω) ∂μ) * ∫⁻ ω, t.indicator (fun _ ↦ 1) (E ω) ∂μ :=
        lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
          (hf.comp hX) (hg.comp hE) (hind.comp hf hg)
      _ = ν (X ⁻¹' s) * μ (E ⁻¹' t) := by
        dsimp only [ν, selectedMeasure]
        simp_rw [← Set.indicator_comp_right X, ← Set.indicator_comp_right E]
        rw [lintegral_indicator hsX, lintegral_indicator htE, withDensity_apply _ hsX]
        simp only [Function.comp_apply, lintegral_const, one_mul, Measure.restrict_apply_univ]
  have hresidual (t : Set (Fin q → ℝ)) (ht : MeasurableSet t) :
      ν (E ⁻¹' t) = μ (E ⁻¹' t) := by
    simpa only [preimage_univ, univ_inter, hν, one_mul] using hrect univ t MeasurableSet.univ ht
  refine ⟨indepFun_iff_measure_inter_preimage_eq_mul.mpr ?_, Measure.ext fun t ht ↦ ?_⟩
  · intro s t hs ht
    rw [hrect s t hs ht, hresidual t ht]
  · rw [Measure.map_apply hE ht, Measure.map_apply hE ht, hresidual t ht]

end WantedExt.Biology.StatisticalGenetics.PearsonAitkenLawleySelectionWanted
