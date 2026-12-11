/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Mutual singularity of measures given by integrable densities

Vanishing of a vector integral on the whole of a set allows cancellation. Vanishing on every
measurable subset instead detects an almost everywhere zero density. This gives the carrier
criterion for a pair of densities relative to the same reference measure.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- **Vanishing of a measure with density on all measurable subsets.**
Let $g$ be an integrable function taking values in a real Banach space, on a measure space
$(X,\mathcal S,\mu)$. On a measurable $S\subseteq X$, the measure $g\,d\mu$ assigns zero
to every measurable subset of $S$ if and only if $g=0$ almost everywhere on $S$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, Exercise 2,
p. 278, https://measure.axler.net/; this local test for a Banach-valued density is derived
here from uniqueness of integrable functions with given set integrals. -/
theorem withDensityᵥ_null_subsets_iff_ae_zero {g : X → V} (hg : Integrable g μ)
    {S : Set X} (hS : MeasurableSet S) :
    (∀ T ⊆ S, MeasurableSet T → μ.withDensityᵥ g T = 0) ↔ g =ᵐ[μ.restrict S] 0 := by
  constructor
  · intro h
    apply hg.integrableOn.ae_eq_zero_of_forall_setIntegral_eq_zero
    intro T hT _
    rw [Measure.restrict_restrict hT, ← withDensityᵥ_apply hg (hT.inter hS)]
    exact h _ inter_subset_right (hT.inter hS)
  · intro h T hTS hT
    rw [withDensityᵥ_apply hg hT]
    exact (integral_congr_ae (h.filter_mono (ae_mono (Measure.restrict_mono_set _ hTS)))).trans
      (integral_zero _ _)

/-- **Mutual singularity of two Banach-valued densities.**
Let $g,h$ be integrable on $(X,\mathcal S,\mu)$ with values in possibly different real
Banach spaces. The measures $g\,d\mu$ and $h\,d\mu$ are mutually singular exactly when,
at $\mu$-almost every $x$, either $g(x)=0$ or $h(x)=0$. Singularity means that some
measurable set and its complement separately carry the two measures.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, Exercise 2,
p. 278, https://measure.axler.net/; the source treats scalar densities. The Banach-valued
version for almost-everywhere strongly measurable representatives is derived here. -/
theorem withDensityᵥ_mutuallySingular_iff_ae_zero_or {g : X → V} {h : X → W}
    (hg : Integrable g μ) (hh : Integrable h μ) :
    μ.withDensityᵥ g ⟂ᵥ μ.withDensityᵥ h ↔ ∀ᵐ x ∂μ, g x = 0 ∨ h x = 0 := by
  constructor
  · rintro ⟨S, hS, h₁, h₂⟩
    have hg₀ := (withDensityᵥ_null_subsets_iff_ae_zero hg hS).mp fun T ht _ ↦ h₁ T ht
    have hh₀ := (withDensityᵥ_null_subsets_iff_ae_zero hh hS.compl).mp fun T ht _ ↦ h₂ T ht
    filter_upwards [(ae_restrict_iff' hS).mp hg₀, (ae_restrict_iff' hS.compl).mp hh₀] with x hx hy
    by_cases hxs : x ∈ S
    · exact Or.inl (hx hxs)
    · exact Or.inr (hy hxs)
  · intro hdis
    let F := hg.aestronglyMeasurable.mk g
    let S := (Function.support F)ᶜ
    have hS : MeasurableSet S :=
      hg.aestronglyMeasurable.stronglyMeasurable_mk.measurableSet_support.compl
    refine VectorMeasure.MutuallySingular.mk S hS
      ((withDensityᵥ_null_subsets_iff_ae_zero hg hS).mpr ?_)
      ((withDensityᵥ_null_subsets_iff_ae_zero hh hS.compl).mpr ?_)
    · apply (ae_restrict_iff' hS).mpr
      filter_upwards [hg.aestronglyMeasurable.ae_eq_mk] with x hx hxs
      exact hx.trans (Function.notMem_support.mp hxs)
    · apply (ae_restrict_iff' hS.compl).mpr
      filter_upwards [hg.aestronglyMeasurable.ae_eq_mk, hdis] with x hx h₀ hxs
      exact h₀.resolve_left fun hgx ↦ hxs (show x ∈ S from fun hfx ↦ hfx (hx.symm.trans hgx))

/-- **Scalar densities are mutually singular exactly when their product vanishes.**
Let $g,h$ be measurable real- or complex-valued functions on $(X,\mathcal S,\mu)$ with
$\int |g|\,d\mu$ and $\int |h|\,d\mu$ both finite. The scalar measures $g\,d\mu$ and
$h\,d\mu$ are mutually singular precisely when the product $g(x)h(x)$ vanishes at
$\mu$-almost every point.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, Exercise 2,
p. 278, https://measure.axler.net/. -/
theorem withDensityᵥ_mutuallySingular_iff_mul_ae_zero {𝕜 : Type*} [RCLike 𝕜] {g h : X → 𝕜}
    (hg : Measurable g) (hh : Measurable h) (hgi : (∫⁻ x, ‖g x‖ₑ ∂μ) ≠ ∞)
    (hhi : (∫⁻ x, ‖h x‖ₑ ∂μ) ≠ ∞) :
    μ.withDensityᵥ g ⟂ᵥ μ.withDensityᵥ h ↔ ∀ᵐ x ∂μ, g x * h x = 0 := by
  rw [withDensityᵥ_mutuallySingular_iff_ae_zero_or
    (show Integrable g μ from ⟨hg.aestronglyMeasurable, hgi.lt_top⟩)
    (show Integrable h μ from ⟨hh.aestronglyMeasurable, hhi.lt_top⟩)]
  simp only [mul_eq_zero]

end MeasureTheory
