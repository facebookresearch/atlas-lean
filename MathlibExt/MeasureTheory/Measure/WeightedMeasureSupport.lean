/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# Absolute continuity between measures with a common reference density

Only the zero sets of the densities matter for comparison of null sets. When the denominator
is finite almost everywhere, one can also construct the change of density by a pointwise ratio.
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ≥0∞}

/-- **Absolute continuity between two weighted measures is a support condition.**
Let $f,g:X\to[0,\infty]$ agree almost everywhere with measurable functions on a measure
space $(X,\mathcal S,\mu)$. Then $f\,d\mu$ is absolutely continuous with respect to $g\,d\mu$
if and only if $g(x)>0$ at almost every point where $f(x)>0$. No finiteness of the base
measure or of either integral is required.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, Exercise 9,
p. 278, https://measure.axler.net/; the two-weight criterion for extended densities is
derived here from the description of null sets for a weighted measure. -/
theorem withDensity_ac_iff_support_imp (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    μ.withDensity f ≪ μ.withDensity g ↔ ∀ᵐ x ∂μ, f x ≠ 0 → g x ≠ 0 := by
  constructor
  · intro hac
    apply (ae_withDensity_iff' hf).mp
    exact hac.ae_le ((ae_withDensity_iff' hg).mpr (ae_of_all μ fun _ ↦ id))
  · intro h
    apply Measure.ae_le_iff_absolutelyContinuous.mp
    intro s hs
    apply (ae_withDensity_iff' hf).mpr
    filter_upwards [h, (ae_withDensity_iff' hg).mp hs] with x hfg hx
    exact fun hf' ↦ hx (hfg hf')

/-- **Changing between weighted measures by the quotient of their densities.**
Let $f,g:X\to[0,\infty]$ be measurable up to $\mu$-null changes, with $g$ finite almost
everywhere. The measure obtained by weighting $g\,d\mu$ by $f/g$ equals $f\,d\mu$ exactly
when $f\,d\mu\ll g\,d\mu$. The quotient on the zero set of $g$ does not affect the weighted
measure; extended arithmetic uses $0/0=0$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, Exercise 9,
p. 278, https://measure.axler.net/; the quotient identity for two densities, which may
vanish, is derived here by multiplying densities on the common carrier. -/
theorem withDensity_div_eq_iff_ac (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hfin : ∀ᵐ x ∂μ, g x ≠ ∞) :
    (μ.withDensity g).withDensity (fun x ↦ f x / g x) = μ.withDensity f ↔
      μ.withDensity f ≪ μ.withDensity g := by
  constructor
  · intro h
    rw [← h]
    exact withDensity_absolutelyContinuous _ _
  · intro hac
    rw [← withDensity_mul₀ (g := fun x ↦ f x / g x) hg (hf.div hg)]
    apply withDensity_congr_ae
    filter_upwards [(withDensity_ac_iff_support_imp hf hg).mp hac, hfin] with x hs ht
    change g x * (f x / g x) = f x
    by_cases hx : g x = 0
    · have hz : f x = 0 := by_contra fun h ↦ hs h hx
      simp [hx, hz]
    · rw [div_eq_mul_inv, mul_left_comm, ENNReal.mul_inv_cancel hx ht, mul_one]

/-- **A finite reference measure is dominated by its integrable density exactly at positivity.**
Let $\mu$ be a finite positive measure, and let $h:X\to[0,\infty)$ be measurable with
$\int h\,d\mu<\infty$. The measure $\nu=h\,d\mu$ is finite and absolutely continuous with
respect to $\mu$. Conversely, $\mu\ll\nu$ holds exactly when $h>0$ almost everywhere for
$\mu$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §9B, Exercise 9,
p. 278, https://measure.axler.net/; finiteness of the weighted measure is made explicit. -/
theorem FiniteMeasure.withDensity_reverse_ac_iff_positive (m : FiniteMeasure X) {h : X → ℝ≥0}
    (hh : Measurable h) (hi : (∫⁻ x, h x ∂(m : Measure X)) ≠ ∞) :
    let ν := (m : Measure X).withDensity (fun x ↦ (h x : ℝ≥0∞))
    IsFiniteMeasure ν ∧ ν ≪ (m : Measure X) ∧
      ((m : Measure X) ≪ ν ↔ ∀ᵐ x ∂(m : Measure X), 0 < h x) := by
  dsimp only
  refine ⟨isFiniteMeasure_withDensity hi, withDensity_absolutelyContinuous _ _, ?_⟩
  have hc := withDensity_ac_iff_support_imp (μ := (m : Measure X))
    (f := fun _ ↦ 1) aemeasurable_const (g := fun x ↦ (h x : ℝ≥0∞)) (by fun_prop)
  rw [show (fun _ : X ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one] at hc
  refine hc.trans (eventually_congr (ae_of_all _ fun x ↦ ?_))
  simp [pos_iff_ne_zero]

end MeasureTheory
