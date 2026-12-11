/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Equality in the endpoint Hölder inequality

An integrable weight detects equality with a constant upper bound precisely where it carries
positive mass. Applying this to the two magnitudes accounts for both null supports and the
case where the essential supremum is not attained.
-/

public section

open Set Filter
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Equality for a bounded factor under a nonnegative integrable weight.**
On a measure space $(X,\mathcal S,\mu)$ let $w:X\to\mathbb R$ be integrable and nonnegative
almost everywhere. Suppose $g:X\to\mathbb R$ agrees almost everywhere with a measurable
function and $0\le g\le M$ almost everywhere for a real $M$. Then
$\int w g\,d\mu=M\int w\,d\mu$ if and only if $g=M$ almost everywhere where $w\ne0$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §7A, Exercise 6,
p. 200, https://measure.axler.net/; the weighted statement for an arbitrary upper bound
is derived here. -/
theorem integral_weight_mul_eq_bound_iff {w g : X → ℝ} {M : ℝ} (hw : Integrable w μ)
    (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x) (hg : AEMeasurable g μ) (hb : ∀ᵐ x ∂μ, g x ∈ Icc 0 M) :
    (∫ x, w x * g x ∂μ) = (∫ x, w x ∂μ) * M ↔ ∀ᵐ x ∂μ, w x ≠ 0 → g x = M := by
  have hi : Integrable (fun x ↦ w x * g x) μ := hw.mul_bdd hg.aestronglyMeasurable
    (hb.mono fun x hx ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2)
  have hle : (fun x ↦ w x * g x) ≤ᵐ[μ] (fun x ↦ w x * M) :=
    (hw0.and hb).mono fun x h ↦ mul_le_mul_of_nonneg_left h.2.2 h.1
  rw [← integral_mul_const, integral_eq_iff_of_ae_le hi (hw.mul_const M) hle]
  exact eventually_congr <| Eventually.of_forall fun x ↦ by
    change w x * g x = w x * M ↔ _
    by_cases h : w x = 0 <;> simp [h]

variable {𝕜 : Type*} [RCLike 𝕜] {f h : X → 𝕜}

private lemma endpoint_eq_iff (hf : MemLp f 1 μ) (hh : MemLp h ∞ μ) :
    lpNorm (fun x ↦ f x * h x) 1 μ = lpNorm f 1 μ * lpNorm h ∞ μ ↔
      ∀ᵐ x ∂μ, f x ≠ 0 → ‖h x‖ = lpNorm h ∞ μ := by
  rw [lpNorm_one_eq_integral_norm (f := fun x ↦ f x * h x)
      (hf.aestronglyMeasurable.mul hh.aestronglyMeasurable),
    lpNorm_one_eq_integral_norm hf.aestronglyMeasurable]
  simp only [norm_mul]
  have hb := ae_le_lpNorm_exponent_top hh
  simpa only [norm_ne_zero_iff] using integral_weight_mul_eq_bound_iff
    (memLp_one_iff_integrable.mp hf).norm (ae_of_all _ fun x ↦ norm_nonneg (f x))
    hh.aestronglyMeasurable.norm.aemeasurable (hb.mono fun x hx ↦ ⟨norm_nonneg _, hx⟩)

/-- **Endpoint Hölder equality means maximal magnitude on the support of the first factor.**
Let $f,h$ be measurable real or complex functions on a measure space. Suppose
$\int |f|\,d\mu<\infty$ and $\|h\|_\infty<\infty$. Then
$\|fh\|_1=\|f\|_1\|h\|_\infty$ if and only if $|h(x)|=\|h\|_\infty$ at almost every point
where $f(x)\ne0$. Here $\|h\|_\infty$ is the essential supremum of $|h|$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §7A, Exercise 6,
p. 200, with Definitions 7.1 and 7.3, p. 194, https://measure.axler.net/. -/
theorem lpNorm_mul_eq_one_mul_top_iff (hf : Measurable f) (hh : Measurable h)
    (hfint : (∫⁻ x, ‖f x‖ₑ ∂μ) ≠ ∞) (hbound : eLpNormEssSup h μ ≠ ∞) :
    lpNorm (fun x ↦ f x * h x) 1 μ = lpNorm f 1 μ * lpNorm h ∞ μ ↔
      ∀ᵐ x ∂μ, f x ≠ 0 → ‖h x‖ = lpNorm h ∞ μ := by
  apply endpoint_eq_iff
  · exact memLp_one_iff_integrable.mpr ⟨hf.aestronglyMeasurable, hfint.lt_top⟩
  · simpa only [memLp_iff, eLpNorm_exponent_top hh.aestronglyMeasurable] using hbound.lt_top

/-- **Strict endpoint Hölder inequality detects loss of magnitude on the support.**
Let $f,h$ be measurable up to null changes on a measure space, with $f$ integrable and $h$
essentially bounded, both real- or complex-valued. Write $M=\|h\|_\infty$. Then
$\|fh\|_1<\|f\|_1M$ if and only if the set $\{x:f(x)\ne0,\ |h(x)|<M\}$ has positive
outer measure. No assumption that $\mu(X)$ is finite is needed.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §7A, Exercise 6,
p. 200, https://measure.axler.net/; the strict inequality criterion and the formulation
for almost-everywhere measurable representatives are derived here. -/
theorem lpNorm_mul_lt_one_mul_top_iff (hf : MemLp f 1 μ) (hh : MemLp h ∞ μ) :
    lpNorm (fun x ↦ f x * h x) 1 μ < lpNorm f 1 μ * lpNorm h ∞ μ ↔
      0 < μ {x | f x ≠ 0 ∧ ‖h x‖ < lpNorm h ∞ μ} := by
  have hb := ae_le_lpNorm_exponent_top hh
  have hle : lpNorm (fun x ↦ f x * h x) 1 μ ≤ lpNorm f 1 μ * lpNorm h ∞ μ := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hh.eLpNorm_ne_top)
      (eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top_of_pos (φ := f) (f := h) 1 zero_lt_one)
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq, endpoint_eq_iff hf hh, pos_iff_ne_zero]
  apply not_congr
  rw [measure_eq_zero_iff_ae_notMem]
  exact eventually_congr <| hb.mono fun x hx ↦ by
    simp [lt_iff_le_and_ne, hx]

end MeasureTheory
