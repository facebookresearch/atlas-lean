/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Subgraphs of extended nonnegative functions

Use the positive half-line as the vertical factor. An infinite value of the function gives an
entire vertical ray, rather than a finite interval with a totalized real endpoint.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, §5B, 5.34–5.35, pp. 133–134
(https://measure.axler.net/).
-/

@[expose] public section

open Set
open scoped ENNReal

namespace MeasureTheory

attribute [local instance] Measure.Subtype.measureSpace

variable {X : Type*}

/-- **Region below an extended nonnegative function.** For $f:X\to[0,\infty]$ on a set $X$,
the region below its graph consists of the pairs $(x,t)\in X\times(0,\infty)$ satisfying
$t<f(x)$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §5B, Definition 5.34, p.
133, https://measure.axler.net/. -/
def positiveSubgraph (f : X → ℝ≥0∞) : Set (X × Ioi (0 : ℝ)) :=
  {z | ENNReal.ofReal (z.2 : ℝ) < f z.1}

/-- **Measurability of the region below a function.** If $X$ is a measurable space and
$f:X\to[0,\infty]$ is measurable, its region $\{(x,t)\in X\times(0,\infty):t<f(x)\}$ belongs
to the product $\sigma$-algebra with the Borel sets on the positive half-line.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §5B, result 5.35, p.
134, https://measure.axler.net/; measurability without a measure on the base is derived here. -/
theorem measurableSet_positiveSubgraph [MeasurableSpace X] {f : X → ℝ≥0∞} (hf : Measurable f) :
    MeasurableSet (positiveSubgraph f) :=
  measurableSet_lt (measurable_subtype_coe.comp measurable_snd).ennreal_ofReal
    (hf.comp measurable_fst)

private lemma volume_below (h : ℝ≥0∞) :
    volume {t : Ioi (0 : ℝ) | ENNReal.ofReal t.val < h} = h := by
  by_cases htop : h = ∞
  · subst h
    simp [ENNReal.ofReal_lt_top, Measure.Subtype.volume_univ measurableSet_Ioi.nullMeasurableSet,
      Real.volume_Ioi]
  have hset : {t : Ioi (0 : ℝ) | ENNReal.ofReal t.val < h} =
      Subtype.val ⁻¹' Ioo 0 h.toReal := by
    ext t
    change ENNReal.ofReal (t : ℝ) < h ↔ 0 < (t : ℝ) ∧ (t : ℝ) < h.toReal
    conv_lhs => rw [← ENNReal.ofReal_toReal htop]
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg t.property.le]
    exact ⟨fun h ↦ ⟨t.property, h⟩, And.right⟩
  rw [hset, volume_preimage_coe measurableSet_Ioi.nullMeasurableSet measurableSet_Ioo,
    inter_eq_self_of_subset_left Ioo_subset_Ioi_self, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_toReal htop]

private instance : SigmaFinite (volume : Measure (Ioi (0 : ℝ))) := by
  refine sigmaFinite_iff.mpr ⟨{
    set := fun n ↦ {t : Ioi (0 : ℝ) | ENNReal.ofReal t.val < n}
    set_mem := fun _ ↦ mem_univ _
    finite := fun n ↦ by rw [volume_below]; exact ENNReal.natCast_lt_top n
    spanning := ?_ }⟩
  apply eq_univ_of_forall
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt t.val
  refine mem_iUnion.mpr ⟨n, ?_⟩
  change ENNReal.ofReal t.val < n
  simpa only [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff_of_nonneg t.property.le]
    using hn

/-- **Product measure of a positive subgraph.** Let $\mu$ be a measure on a measurable space
$X$ and $f:X\to[0,\infty]$ be measurable. The product of $\mu$ and Lebesgue measure on
$(0,\infty)$ gives $\{(x,t):0<t<f(x)\}$ measure $\int_X f\,d\mu$, with infinite values
allowed.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §5B, result 5.35, p.
134, https://measure.axler.net/; the formula for an arbitrary base measure is derived here from
the $\sigma$-finite setting. -/
theorem measure_positiveSubgraph [MeasurableSpace X] (μ : Measure X) {f : X → ℝ≥0∞}
    (hf : Measurable f) : (μ.prod volume) (positiveSubgraph f) = ∫⁻ x, f x ∂μ := by
  rw [Measure.prod_apply (measurableSet_positiveSubgraph hf)]
  exact lintegral_congr fun x ↦ volume_below (f x)

/-- **Layer formula with possibly infinite heights.** Suppose $\mu$ is an s-finite measure
(a countable sum of finite measures) on a measurable space $X$ and $f:X\to[0,\infty]$ is
measurable. Then $\int_X f\,d\mu=\int_{(0,\infty)}\mu\{x:f(x)>t\}\,dt$, where the latter
integral uses Lebesgue measure on the positive half-line.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §5B, result 5.35, p.
134, https://measure.axler.net/; the source takes a $\sigma$-finite base measure and the
s-finite statement is derived here. -/
theorem lintegral_eq_lintegral_positive_levels [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ t : Ioi (0 : ℝ), μ {x | ENNReal.ofReal (t : ℝ) < f x} := by
  rw [← measure_positiveSubgraph μ hf]
  exact Measure.prod_apply_symm (measurableSet_positiveSubgraph hf)

end MeasureTheory
