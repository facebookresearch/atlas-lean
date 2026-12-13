/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import MathlibExt.MeasureTheory.VectorMeasure.RegularVariation

/-!
# Polar decomposition of real and complex measures

A scalar measure admits a measurable density of modulus one with respect to its total
variation. First reconstruct a complex measure from its real and imaginary Radon–Nikodym
derivatives. The variation formula for a measure with a density then identifies the norm of
the density almost everywhere. Changing a representative on the exceptional null set gives
a density that takes values in the unit sphere everywhere.

## References

Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, results 9.36 and 9.41,
pp. 272–274 (open-access PDF dated 12 June 2026).
-/

public section

namespace MeasureTheory

open Measure VectorMeasure
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- **Recovery of an absolutely continuous complex measure from its derivative.** Let $c$ be
 a complex measure and $μ$ a σ-finite positive measure on the same measurable space. If $c$
 vanishes on every measurable $μ$-null set, its density with respect to $μ$ is the complex
 function formed from the Radon–Nikodym derivatives of its real and imaginary parts: integrating
 that function on each measurable set gives the value of $c$ there.

Source: proved here. The identification of this density with the complex function built from
Mathlib's Radon–Nikodym derivatives `rnDeriv` of the real and imaginary parts is derived here.
See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, result 9.36,
p. 272 (open-access PDF dated 12 June 2026). -/
theorem ComplexMeasure.withDensityᵥ_rnDeriv_eq (c : ComplexMeasure X) (μ : Measure X)
    [SigmaFinite μ] (hc : c ≪ᵥ μ.toENNRealVectorMeasure) : μ.withDensityᵥ (c.rnDeriv μ) = c := by
  have hr : c.re ≪ᵥ μ.toENNRealVectorMeasure := fun {_} hs ↦ congrArg Complex.re (hc hs)
  have hi : c.im ≪ᵥ μ.toENNRealVectorMeasure := fun {_} hs ↦ congrArg Complex.im (hc hs)
  ext s hs : 1
  rw [withDensityᵥ_apply (c.integrable_rnDeriv μ) hs]
  apply Complex.ext
  · rw [← RCLike.re_eq_complex_re, ← integral_re (c.integrable_rnDeriv μ).integrableOn]
    change ∫ x in s, c.re.rnDeriv μ x ∂μ = c.re s
    rw [← withDensityᵥ_apply (c.re.integrable_rnDeriv μ) hs, c.re.withDensityᵥ_rnDeriv_eq μ hr]
  · rw [← RCLike.im_eq_complex_im, ← integral_im (c.integrable_rnDeriv μ).integrableOn]
    change ∫ x in s, c.im.rnDeriv μ x ∂μ = c.im s
    rw [← withDensityᵥ_apply (c.im.integrable_rnDeriv μ) hs, c.im.withDensityᵥ_rnDeriv_eq μ hi]

private theorem exists_unit_density {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {v : VectorMeasure X E}
    [SigmaFinite v.variation] {f : X → E} (hf : Integrable f v.variation)
    (hv : v.variation.withDensityᵥ f = v) (u : E) (hu : ‖u‖ = 1) :
    ∃ h : X → E, Measurable h ∧ (∀ x, ‖h x‖ = 1) ∧ v.variation.withDensityᵥ h = v := by
  classical
  have hvar : v.variation.withDensity (fun x ↦ ‖f x‖ₑ) = v.variation :=
    (Measure.variation_withDensityᵥ hf).symm.trans (congrArg VectorMeasure.variation hv)
  have hder := Measure.rnDeriv_withDensity₀ _ hf.aestronglyMeasurable.eNorm
  rw [hvar] at hder
  have hone := hder.symm.trans (Measure.rnDeriv_self v.variation)
  let g := hf.aestronglyMeasurable.mk f
  have hm : Measurable g := hf.aestronglyMeasurable.measurable_mk
  let h := fun x ↦ if ‖g x‖ = 1 then g x else u
  have heq : h =ᵐ[v.variation] f := by
    filter_upwards [hone, hf.aestronglyMeasurable.ae_eq_mk] with x hx hfg
    have hx' : ‖f x‖ = 1 := by simpa using congrArg ENNReal.toReal hx
    change f x = g x at hfg
    simp [h, ← hfg, hx']
  refine ⟨h, Measurable.ite (measurableSet_eq_fun hm.norm measurable_const) hm measurable_const,
    fun x ↦ ?_, (WithDensityᵥEq.congr_ae heq).trans hv⟩
  by_cases hx : ‖g x‖ = 1 <;> simp [h, hx, hu]

/-- **Sign density of a real measure.** On any measurable space, a real-valued signed
 measure $s$ has a measurable real density $h$ with respect to its total variation:
 $s(A)=\int_A h\,d|s|$ for each measurable $A$, and $|h(x)|=1$ at every point.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282,
§9B, result 9.41(a), p. 274 (open-access PDF dated 12 June 2026). -/
theorem SignedMeasure.exists_sign_density_variation (s : SignedMeasure X) :
    ∃ h : X → ℝ, Measurable h ∧ (∀ x, |h x| = 1) ∧ s.variation.withDensityᵥ h = s := by
  let : IsFiniteMeasure s.variation := s.isFiniteMeasure_variation
  exact exists_unit_density (s.integrable_rnDeriv s.variation)
    (s.withDensityᵥ_rnDeriv_eq s.variation s.absolutelyContinuous) 1 norm_one

/-- **Unit-circle density of a complex measure.** On any measurable space, a complex measure
 $c$ has a measurable complex density $h$ with respect to its total variation:
 $c(A)=\int_A h\,d|c|$ for each measurable $A$. The values $h(x)$ lie on the unit circle
 for every $x$, including on exceptional null sets.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282,
§9B, result 9.41(b), p. 274 (open-access PDF dated 12 June 2026). -/
theorem ComplexMeasure.exists_unit_density_variation (c : ComplexMeasure X) :
    ∃ h : X → ℂ, Measurable h ∧ (∀ x, ‖h x‖ = 1) ∧ c.variation.withDensityᵥ h = c := by
  let : IsFiniteMeasure c.variation := c.isFiniteMeasure_variation
  exact exists_unit_density (c.integrable_rnDeriv c.variation)
    (c.withDensityᵥ_rnDeriv_eq c.variation c.absolutelyContinuous) 1 norm_one

end MeasureTheory
