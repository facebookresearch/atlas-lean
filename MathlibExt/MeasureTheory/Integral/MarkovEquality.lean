/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Equality in Markov's inequality

The usual proof integrates a threshold indicator below the integrand. When their finite
integrals coincide, the two functions agree almost everywhere.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Equality in the multiplicative Markov bound.**
On a measure space $(X,\mu)$ let $f:X\to[0,\infty]$ be almost everywhere measurable and have
finite integral. For $c\in[0,\infty]$, equality $c\,\mu\{x:f(x)\ge c\}=\int f\,d\mu$ holds
exactly when $f(x)\in\{0,c\}$ almost everywhere. Multiplication uses $0\cdot\infty=0$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §4A, proof of 4.1,
p. 102 and Exercise 3, p. 106, https://measure.axler.net/; the equality criterion for the
extended nonnegative integral, including zero and infinite thresholds, is derived here. -/
theorem markov_mul_eq_iff_ae_two_values {f : X → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hi : (∫⁻ x, f x ∂μ) ≠ ∞) (c : ℝ≥0∞) :
    c * μ {x | c ≤ f x} = ∫⁻ x, f x ∂μ ↔ ∀ᵐ x ∂μ, f x = 0 ∨ f x = c := by
  let S := {x | c ≤ f x}
  have hm : NullMeasurableSet S μ := nullMeasurableSet_le aemeasurable_const hf
  let g := S.indicator (fun _ ↦ c)
  have hle (x : X) : g x ≤ f x := by
    by_cases h : x ∈ S
    · simpa [g, h] using (show c ≤ f x from h)
    · simp [g, h]
  have hfin : (∫⁻ x, g x ∂μ) ≠ ∞ := ne_top_of_le_ne_top hi (lintegral_mono hle)
  rw [← lintegral_indicator_const₀ hm, lintegral_eq_iff_ae_eq_of_ae_le hfin hf (ae_of_all μ hle)]
  constructor
  · intro h
    filter_upwards [h] with x hx
    by_cases hS : x ∈ S
    · exact Or.inr (by simpa [g, hS] using hx.symm)
    · exact Or.inl (by simpa [g, hS] using hx.symm)
  · intro h
    filter_upwards [h] with x hx
    rcases hx with hx | hx
    · by_cases hS : x ∈ S
      · have hc : c = 0 := le_antisymm ((show c ≤ f x from hS).trans_eq hx) zero_le
        simp [g, hx, hc]
      · simp [g, hS, hx]
    · have hS : x ∈ S := hx.ge
      simp [g, hS, hx]

/-- **Two absolute values characterize a sharp Markov threshold.**
Let $h:X\to\mathbb R$ be integrable for a measure $\mu$, and let $c>0$. Then
$\mu\{x:|h(x)|\ge c\}=\|h\|_1/c$ if and only if $|h(x)|$ equals either zero or $c$ for
$\mu$-almost every $x$, where $\|h\|_1=\int_X |h|\,d\mu$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §4A, proof of 4.1,
p. 102 and Exercise 3, p. 106, https://measure.axler.net/; the characterization of equality
in terms of the two absolute values is derived here. Axler assumes a measurable real function
(Definition 3.40, p. 95). The version for functions equal almost everywhere to a measurable
representative is derived here; changing the representative preserves both the integral and the
measures of the threshold sets. -/
theorem markov_eq_iff_ae_abs_zero_or_eq {h : X → ℝ} (hi : Integrable h μ) {c : ℝ} (hc : 0 < c) :
    μ {x | c ≤ |h x|} = ENNReal.ofReal ((∫ x, |h x| ∂μ) / c) ↔ ∀ᵐ x ∂μ, |h x| = 0 ∨ |h x| = c := by
  have hset : {x | c ≤ |h x|} = {x | ENNReal.ofReal c ≤ ‖h x‖ₑ} := by
    ext x
    simp [← ofReal_norm, Real.norm_eq_abs]
  rw [hset, ENNReal.ofReal_div_of_pos hc, ENNReal.eq_div_iff (ENNReal.ofReal_pos.mpr hc).ne'
    ENNReal.ofReal_ne_top]
  simp_rw [← Real.norm_eq_abs]
  rw [ofReal_integral_norm_eq_lintegral_eNorm hi,
    markov_mul_eq_iff_ae_two_values hi.aestronglyMeasurable.eNorm hi.hasFiniteIntegral.ne]
  simp [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) hc.le]

/-- **At most one positive threshold attains Markov's inequality.**
If $h:X\to\mathbb R$ is integrable for $\mu$ and $\|h\|_1=\int_X|h|\,d\mu>0$, the set of
positive numbers $c$ such that $\mu\{x:|h(x)|\ge c\}=\|h\|_1/c$ contains at most one element.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §4A, Exercise 3,
p. 106, https://measure.axler.net/. Axler assumes a measurable real function (Definition 3.40,
p. 95). The version for functions equal almost everywhere to a measurable representative is
derived here; changing the representative preserves both the integral and the measures of the
threshold sets. -/
theorem subsingleton_markov_equality_thresholds {h : X → ℝ} (hi : Integrable h μ)
    (hn : 0 < ∫ x, |h x| ∂μ) :
    {c : ℝ | 0 < c ∧ μ {x | c ≤ |h x|} = ENNReal.ofReal ((∫ x, |h x| ∂μ) / c)}.Subsingleton := by
  rintro c ⟨hc, hc'⟩ d ⟨hd, hd'⟩
  by_contra hne
  have hz : (fun x ↦ |h x|) =ᵐ[μ] 0 := by
    filter_upwards [(markov_eq_iff_ae_abs_zero_or_eq hi hc).mp hc',
      (markov_eq_iff_ae_abs_zero_or_eq hi hd).mp hd'] with x hx hy
    rcases hx with a | a
    · exact a
    · exact hy.resolve_right fun b ↦ hne (a.symm.trans b)
  have h0 := integral_congr_ae hz
  simp only [Pi.zero_apply, integral_zero] at h0
  exact hn.ne' h0

end MeasureTheory
