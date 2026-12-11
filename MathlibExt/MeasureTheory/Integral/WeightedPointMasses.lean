/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Integration and finiteness for weighted point masses

For one weight per point and measurable singletons, s-finiteness is equivalent to countability
of the nonzero support. For σ-finiteness every weight must also be finite. The ambient space
need not be countable.
-/

public section

open Set Function MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {X ι : Type*} [MeasurableSpace X]

/-- **Nonnegative integration against a sum of weighted point masses.**
Let $a_i$ be points of a measurable space $X$, indexed by any set $I$, and let
$w_i\in[0,\infty]$. If $f:X\to[0,\infty]$ is measurable and $\mu=\sum_{i\in I}w_i\delta_{a_i}$,
then $\int f\,d\mu=\sum_{i\in I} w_i f(a_i)$. The sum of nonnegative terms is the supremum of
its finite subsums, and zero times infinity is zero.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §3A, Exercise 7,
p. 85, https://measure.axler.net/; the source takes the power-set σ-algebra and one weight
per point. The arbitrary index family is derived here using integration against sums of measures. -/
theorem lintegral_weighted_point_masses_of_measurable (a : ι → X) (w : ι → ℝ≥0∞)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(Measure.sum (fun i ↦ w i • Measure.dirac (a i))) = ∑' i, w i * f (a i) := by
  simp [lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac' _ hf]

/-- **Weighted point evaluation for arbitrary nonnegative integrands.**
Suppose singletons are measurable in $X$. Given any $a:I\to X$, weights $w:I\to[0,\infty]$,
and function $f:X\to[0,\infty]$, its lower Lebesgue integral with respect to
$\sum_{i\in I} w_i\delta_{a_i}$ equals $\sum_{i\in I}w_i f(a_i)$, without a measurability
assumption on $f$. Both sides use the convention $0\cdot\infty=\infty\cdot0=0$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §3A, Exercise 7,
p. 85, https://measure.axler.net/; measurable singletons replace the power-set σ-algebra,
and the arbitrary indexing and lower-integral form are derived here. -/
theorem lintegral_weighted_point_masses [MeasurableSingletonClass X] (a : ι → X) (w : ι → ℝ≥0∞)
    (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂(Measure.sum (fun i ↦ w i • Measure.dirac (a i))) = ∑' i, w i * f (a i) := by
  simp [lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac]

/-- **Integration from the setwise formula for weighted counting measure.**
Equip $X$ with its power-set σ-algebra. Let $w,f:X\to[0,\infty]$ be arbitrary, and suppose a
measure $\mu$ satisfies $\mu(E)=\sum_{x\in E}w(x)$ for every $E\subseteq X$. Then
$\int_X f\,d\mu=\sum_{x\in X}w(x)f(x)$. Both sums use the supremum of finite subsums, with
zero times infinity equal to zero.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §3A, Exercise 7,
p. 85, https://measure.axler.net/. -/
theorem lintegral_weighted_counting_of_apply [DiscreteMeasurableSpace X] (w f : X → ℝ≥0∞)
    (μ : Measure X) (hμ : ∀ E : Set X, μ E = ∑' x : E, w x) :
    ∫⁻ x, f x ∂μ = ∑' x, w x * f x := by
  classical
  have eqn : μ = Measure.sum (fun x ↦ w x • Measure.dirac x) := by
    ext E hE
    rw [hμ, tsum_subtype, Measure.sum_apply _ hE]
    apply tsum_congr
    intro x
    by_cases hx : x ∈ E <;> simp [Measure.dirac_apply' _ hE, hx]
  rw [eqn]
  exact lintegral_weighted_point_masses id w f

private lemma sum_weights_support (w : X → ℝ≥0∞) :
    Measure.sum (fun x : X ↦ w x • Measure.dirac x) =
      Measure.sum (fun x : support w ↦ w x.val • Measure.dirac x.val) := by
  classical
  rw [← Measure.sum_extend_zero (f := (Subtype.val : support w → X)) Subtype.val_injective]
  congr 1
  funext x
  by_cases h : x ∈ support w
  · exact (Subtype.val_injective.extend_apply (fun x : support w ↦ w x.val • Measure.dirac x.val)
      0 ⟨x, h⟩).symm
  · rw [Function.extend_apply' _ _ _ (by simpa using h)]
    simp [notMem_support.mp h]

/-- **Countability of the positive weights characterizes s-finiteness.**
Let singletons in a measurable space $X$ be measurable and let $w:X\to[0,\infty]$. The measure
$\sum_{x\in X}w(x)\delta_x$ can be expressed as a countable sum of finite measures exactly
when $\{x:w(x)>0\}$ is countable. Individual weights may be infinite.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §2C, Example 2.55,
p. 42, and §5A, 5.18–5.19, p. 123, https://measure.axler.net/; the sources give weighted
counting and a σ-finiteness example. The s-finiteness criterion is derived here. -/
theorem sFinite_weighted_counting_iff [MeasurableSingletonClass X] (w : X → ℝ≥0∞) :
    SFinite (Measure.sum (fun x ↦ w x • Measure.dirac x)) ↔ (support w).Countable := by
  constructor
  · intro h
    let _ := h
    have hc := Measure.countable_meas_pos_of_disjoint_iUnion
      (μ := Measure.sum (fun x ↦ w x • Measure.dirac x)) (fun x : X ↦ measurableSet_singleton x)
      (fun i j hij ↦ disjoint_singleton.mpr hij)
    simpa [Function.support, Measure.sum_smul_dirac_singleton, pos_iff_ne_zero] using hc
  · intro hc
    let _ := hc.to_subtype
    rw [sum_weights_support]
    infer_instance

/-- **Sigma-finiteness of weighted counting measure.**
On a measurable space $X$ with measurable singletons, give each $x$ a weight
$w(x)\in[0,\infty]$. Then $\sum_{x\in X} w(x)\delta_x$ is σ-finite exactly when only
countably many points have nonzero weight and no point has infinite weight.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §5A, Definition 5.18
and Example 5.19, p. 123, and §2C, Example 2.55, p. 42, https://measure.axler.net/; the
weighted criterion is derived here by separating the support into singletons and its complement. -/
theorem sigmaFinite_weighted_counting_iff [MeasurableSingletonClass X] (w : X → ℝ≥0∞) :
    SigmaFinite (Measure.sum (fun x ↦ w x • Measure.dirac x)) ↔
      (support w).Countable ∧ ∀ x, w x ≠ ∞ := by
  classical
  let μ := Measure.sum (fun x ↦ w x • Measure.dirac x)
  have hpoint (x : X) : μ {x} = w x := Measure.sum_smul_dirac_singleton
  constructor
  · intro h
    let _ := h
    exact ⟨(sFinite_weighted_counting_iff w).mp inferInstance, fun x ↦ by
      rw [← hpoint]; exact (measure_singleton_lt_top (μ := μ)).ne⟩
  · rintro ⟨hc, hfinite⟩
    let S := support w
    have hz : μ Sᶜ = 0 := by
      rw [show μ = _ from sum_weights_support w, Measure.sum_apply _ hc.measurableSet.compl]
      apply tsum_eq_zero_iff.mpr
      intro x
      simp [Measure.dirac_apply', hc.measurableSet.compl, x.property]
    apply Measure.sigmaFinite_of_countable (S := insert Sᶜ ((fun x : X ↦ {x}) '' S))
      ((hc.image _).insert _)
    · rintro s (hs | hs)
      · subst s; exact hz.trans_lt ENNReal.zero_lt_top
      · obtain ⟨x, _, rfl⟩ := hs
        exact (hpoint x).trans_lt (lt_top_iff_ne_top.mpr (hfinite x))
    · ext x
      by_cases hx : x ∈ S
      · exact iff_of_true (mem_sUnion.mpr ⟨{x}, Or.inr ⟨x, hx, rfl⟩, rfl⟩) trivial
      · exact iff_of_true (mem_sUnion.mpr ⟨Sᶜ, Or.inl rfl, hx⟩) trivial

end MeasureTheory
