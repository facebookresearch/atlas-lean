/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The area of a lake at a depth

A lake is described by its footprint `F`, a set of horizontal locations carrying a measure `μ` of
horizontal area, and by the depth `d x` of its bed below a fixed water surface at each location
`x`. Its hypsographic area at depth `z` is the horizontal area `μ (F ∩ {x | z ≤ d x})` of the part
of the footprint where the bed lies at depth `z` or deeper. Giving one depth per location means
that the water at each location fills a single column from the surface down to the bed: the model
has no submerged overhangs or cavities.

The intended setting is the plane with Lebesgue measure as `μ`, a measurable footprint of finite
area, and a bounded, measurable, nonnegative depth. The definition places no condition on them;
each lemma states the hypotheses it needs.

## Main definitions

* `Domains.EarthScience.hypsographicArea`: the hypsographic area at a depth.

## Main results

* `Domains.EarthScience.hypsographicArea_antitone`: the area does not increase with depth.
* `Domains.EarthScience.measure_prod_waterLayer_eq_setLIntegral_hypsographicArea`: the volume of
  the water between two depths is the integral of the area over those depths.

The other lemmas give the area at a depth reached everywhere in the footprint (the footprint's
area, for instance at depth zero for a nonnegative depth), its vanishing below the deepest point,
its bound by the footprint's area, and its measurability as a function of the depth.
-/

@[expose] public section

namespace Domains.EarthScience

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- **Hypsographic area of a lake.** Let $X$ be a measurable space of horizontal locations and
$\mu$ a measure on $X$ giving horizontal area. For a lake footprint $F \subseteq X$, a function
$d : X \to \mathbb{R}$ giving the depth of the bed below a fixed water surface at each location,
and a depth $z \in \mathbb{R}$, the hypsographic area of the lake at depth $z$ is

$$A(z) = \mu(\{x \in F : d(x) \ge z\}),$$

the horizontal area, a value in $[0, \infty]$, of the locations of the footprint at which the bed
lies at depth $z$ or deeper. It is an absolute area, not a fraction of the surface area. Giving
one depth $d(x)$ per location means that the water at $x$ fills one column from the surface down
to the bed, with no submerged overhangs or cavities. No condition is placed on $F$, $d$ or $z$.

Source: the page "The lake's area at depth", which states the definition for the plane
$\mathbb{R}^2$ with Lebesgue measure as $\mu$, a measurable footprint of finite area, a bounded,
measurable and nonnegative depth, and depths $z \ge 0$. -/
noncomputable def hypsographicArea (μ : Measure X) (F : Set X) (d : X → ℝ) (z : ℝ) : ℝ≥0∞ :=
  μ (F ∩ {x | z ≤ d x})

/-- **The hypsographic area does not increase with depth.** Let $\mu$ be a measure on a measurable
space $X$, let $F \subseteq X$ and $d : X \to \mathbb{R}$, and let
$A(z) = \mu(\{x \in F : d(x) \ge z\})$ be the hypsographic area at depth $z$ of the lake with
footprint $F$ and depth function $d$. Then $A(z_2) \le A(z_1)$ for all real numbers
$z_1 \le z_2$.

Source: derived here. -/
theorem hypsographicArea_antitone (μ : Measure X) (F : Set X) (d : X → ℝ) :
    Antitone (hypsographicArea μ F d) := fun _ _ h =>
  measure_mono (inter_subset_inter_right F fun _ hx => h.trans hx)

-- The hypsographic area is at most the area of the footprint.
theorem hypsographicArea_le_measure (μ : Measure X) (F : Set X) (d : X → ℝ) (z : ℝ) :
    hypsographicArea μ F d z ≤ μ F :=
  measure_mono inter_subset_left

-- A footprint of finite area has a finite hypsographic area at every depth.
theorem hypsographicArea_ne_top {μ : Measure X} {F : Set X} (hF : μ F ≠ ∞) (d : X → ℝ)
    (z : ℝ) : hypsographicArea μ F d z ≠ ∞ :=
  ne_top_of_le_ne_top hF (hypsographicArea_le_measure μ F d z)

-- At a depth that the bed reaches everywhere in the footprint, the hypsographic area is the
-- area of the whole footprint.
theorem hypsographicArea_eq_measure_of_forall_le {μ : Measure X} {F : Set X} {d : X → ℝ} {z : ℝ}
    (h : ∀ x ∈ F, z ≤ d x) : hypsographicArea μ F d z = μ F := by
  rw [hypsographicArea, inter_eq_left.2 fun x hx => h x hx]

-- For a nonnegative depth, the hypsographic area at depth zero is the area of the footprint.
theorem hypsographicArea_zero {μ : Measure X} {F : Set X} {d : X → ℝ}
    (h : ∀ x ∈ F, 0 ≤ d x) : hypsographicArea μ F d 0 = μ F :=
  hypsographicArea_eq_measure_of_forall_le h

-- Below the deepest point of the bed, the hypsographic area is zero.
theorem hypsographicArea_eq_zero_of_forall_lt {μ : Measure X} {F : Set X} {d : X → ℝ} {z : ℝ}
    (h : ∀ x ∈ F, d x < z) : hypsographicArea μ F d z = 0 := by
  have hempty : F ∩ {x | z ≤ d x} = ∅ :=
    eq_empty_of_forall_notMem fun x hx => not_le.2 (h x hx.1) hx.2
  rw [hypsographicArea, hempty, measure_empty]

-- The hypsographic area is a measurable function of the depth.
theorem measurable_hypsographicArea (μ : Measure X) (F : Set X) (d : X → ℝ) :
    Measurable (hypsographicArea μ F d) :=
  (hypsographicArea_antitone μ F d).measurable

/-- **Volume between two depths from the area-at-depth curve.** Let $X$ be a measurable space of
horizontal locations with an s-finite measure $\mu$ of horizontal area (a countable sum of finite
measures, such as Lebesgue measure on the plane), let $F \subseteq X$ be a measurable footprint and
$d : X \to \mathbb{R}$ a measurable depth function, and let
$A(z) = \mu(\{x \in F : d(x) \ge z\})$ be the hypsographic area at depth $z$. Measure volume in
$X \times \mathbb{R}$, whose second coordinate is a depth below the water surface, by the product
of $\mu$ and Lebesgue measure. Then for real numbers $a$ and $b$ with $a \ge 0$, the water between
the depths $a$ and $b$,

$$\{(x, z) \in X \times \mathbb{R} : x \in F,\ 0 \le z \le d(x),\ a \le z \le b\},$$

where the water at each location $x \in F$ fills the depths from $0$ at the surface down to $d(x)$
at the bed, has volume

$$\int_{[a,b]} A(z)\,dz,$$

the Lebesgue integral of the $[0, \infty]$-valued function $A$ over the interval $[a, b]$, which
is empty when $b < a$.

Source: the page "The lake's area at depth" (section Reading the curve), which states the formula
for depths $0 \le a < b$ of a lake in the plane $\mathbb{R}^2$ with Lebesgue measure as $\mu$, a
measurable footprint of finite area and a bounded, measurable, nonnegative depth. -/
theorem measure_prod_waterLayer_eq_setLIntegral_hypsographicArea (μ : Measure X) [SFinite μ]
    {F : Set X} (hF : MeasurableSet F) {d : X → ℝ} (hd : Measurable d) {a : ℝ} (ha : 0 ≤ a)
    (b : ℝ) :
    μ.prod volume {p : X × ℝ | p.1 ∈ F ∧ 0 ≤ p.2 ∧ p.2 ≤ d p.1 ∧ p.2 ∈ Icc a b} =
      ∫⁻ z in Icc a b, hypsographicArea μ F d z := by
  have hs : MeasurableSet {p : X × ℝ | p.1 ∈ F ∧ 0 ≤ p.2 ∧ p.2 ≤ d p.1 ∧ p.2 ∈ Icc a b} :=
    (measurable_fst hF).inter <| (measurableSet_le measurable_const measurable_snd).inter <|
      (measurableSet_le measurable_snd (hd.comp measurable_fst)).inter
        (measurable_snd measurableSet_Icc)
  rw [Measure.prod_apply_symm hs, ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ Icc a b
  · rw [indicator_of_mem hz, hypsographicArea]
    congr 1
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_inter_iff]
    exact ⟨fun h => ⟨h.1, h.2.2.1⟩, fun h => ⟨h.1, ha.trans hz.1, h.2, hz⟩⟩
  · rw [indicator_of_notMem hz]
    convert measure_empty (μ := μ)
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun h => hz h.2.2.2

end Domains.EarthScience
