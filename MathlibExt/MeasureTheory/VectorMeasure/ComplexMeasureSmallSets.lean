/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.VectorMeasure.RegularVariation
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.TFAE

/-!
# Null sets and small sets for a complex measure

Passing to variation replaces cancellation by a positive measure. For finite variation its
Radon–Nikodym density turns absolute continuity into uniform control of the mass of small sets.
-/

public section

open Set
open scoped ENNReal NNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- **A vector measure and its variation have the same absolute continuity criterion.**
Let $v$ be a countably additive measure with values in a normed abelian group, and let $\mu$
be a positive measure on the same measurable space. The vector measure vanishes on every
measurable $\mu$-null set if and only if its total variation is absolutely continuous with
respect to $\mu$. Neither measure is required to be finite.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, Exercise 10(a,b),
p. 279, https://measure.axler.net/; the book treats complex measures. The normed-group version
is derived here using the measurable-subset criterion for zero variation. -/
theorem VectorMeasure.absolutelyContinuous_iff_variation_ac {V : Type*} [NormedAddCommGroup V]
    (v : VectorMeasure X V) (μ : Measure X) : v ≪ᵥ μ.toENNRealVectorMeasure ↔ v.variation ≪ μ := by
  constructor
  · intro h
    refine Measure.AbsolutelyContinuous.mk fun s hs hz ↦
      (VectorMeasure.variation_apply_eq_zero hs).2 (fun t hts ht ↦ h ?_)
    rw [Measure.toENNRealVectorMeasure_apply_measurable ht]
    exact measure_mono_null hts hz
  · intro h
    refine VectorMeasure.AbsolutelyContinuous.mk fun s hs hz ↦ ?_
    rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at hz
    exact (VectorMeasure.variation_apply_eq_zero hs).1 (h hz) s (Subset.rfl) hs

/-- **Absolute continuity of a complex measure, its variation, and its two components.**
For a complex measure $\nu$ and a positive measure $\mu$ on one measurable space, the
following conditions are equivalent: $\nu\ll\mu$; $|\nu|\ll\mu$; and both the real and
imaginary signed parts of $\nu$ are absolutely continuous with respect to $\mu$.
Here $|\nu|$ denotes the total variation measure.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, Exercise 10,
p. 279, https://measure.axler.net/. -/
theorem ComplexMeasure.absolutelyContinuous_variation_parts_tfae (ν : ComplexMeasure X)
    (μ : Measure X) : List.TFAE [ν ≪ᵥ μ.toENNRealVectorMeasure, ν.variation ≪ μ,
      ν.re ≪ᵥ μ.toENNRealVectorMeasure ∧ ν.im ≪ᵥ μ.toENNRealVectorMeasure] := by
  tfae_have 1 ↔ 2 := ν.absolutelyContinuous_iff_variation_ac μ
  tfae_have 1 ↔ 3 := ν.absolutelyContinuous_ennreal_iff _
  tfae_finish

/-- **Small-set tests for absolute continuity of a complex measure.**
Let $\nu$ be a complex measure and $\mu$ a positive $\sigma$-finite measure on the same
measurable space. The following three conditions are equivalent: $\nu\ll\mu$; for each
$\varepsilon>0$ there exists $\delta>0$ such that measurable $E$ with $\mu(E)<\delta$
satisfy $|\nu(E)|<\varepsilon$; and the same small-set test holds with the total variation
$|\nu|(E)$ in place of the modulus of the complex mass. Both thresholds are finite reals.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, Exercise 14,
p. 279, https://measure.axler.net/. -/
theorem ComplexMeasure.absolutelyContinuous_small_sets_tfae (ν : ComplexMeasure X)
    (μ : Measure X) [SigmaFinite μ] : List.TFAE [ν ≪ᵥ μ.toENNRealVectorMeasure,
      ∀ ε : ℝ≥0, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧
        ∀ E, MeasurableSet E → μ E < δ → ‖ν E‖ₑ < ε,
      ∀ ε : ℝ≥0, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧
        ∀ E, MeasurableSet E → μ E < δ → ν.variation E < ε] := by
  tfae_have 1 → 3 := by
    intro h ε hε
    have hv := (ν.absolutelyContinuous_iff_variation_ac μ).mp h
    let := ν.isFiniteMeasure_variation
    have hfin : (∫⁻ x, ν.variation.rnDeriv μ x ∂μ) ≠ ∞ := by
      rw [Measure.lintegral_rnDeriv hv]
      exact measure_ne_top _ _
    obtain ⟨d, hd, hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin
      (ENNReal.coe_ne_zero.mpr hε.ne')
    obtain ⟨δ, hδ, hδd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hd
    refine ⟨δ, ENNReal.coe_pos.mp hδ, fun E hE he ↦ ?_⟩
    rw [← Measure.setLIntegral_rnDeriv' hv hE]
    exact hsmall E (he.trans hδd)
  tfae_have 3 → 2 := by
    intro h ε hε
    obtain ⟨δ, hδ, h⟩ := h ε hε
    exact ⟨δ, hδ, fun E hE hs ↦ (ν.eNorm_measure_le_variation E).trans_lt (h E hE hs)⟩
  tfae_have 2 → 1 := by
    intro h
    refine VectorMeasure.AbsolutelyContinuous.mk fun E hE hz ↦ ?_
    rw [Measure.toENNRealVectorMeasure_apply_measurable hE] at hz
    by_contra hn
    obtain ⟨ε, hε, hεν⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (eNorm_pos.mpr hn)
    obtain ⟨δ, hδ, hsmall⟩ := h ε (ENNReal.coe_pos.mp hε)
    exact (hsmall E hE (hz ▸ ENNReal.coe_pos.mpr hδ)).not_ge hεν.le
  tfae_finish

end MeasureTheory
