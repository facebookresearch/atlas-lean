/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.ProjIcc

/-!
# A planar region between two continuous graphs

Away from the two vertical end lines, a vertical section of the boundary contains at most the
two graph values. This allows a direct proof of the null-boundary criterion for Jordan measure.
-/

public section

open Set Filter MeasureTheory Bornology
open scoped Topology

namespace RegionBetween

variable {a b : ℝ} {f g : ℝ → ℝ}

private theorem isOpen_strip (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    IsOpen (regionBetween f g (Ioo a b)) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨hx, hl, hu⟩ := hz
  have hI := Icc_mem_nhds hx.1 hx.2
  have hF := ((hf _ (Ioo_subset_Icc_self hx)).continuousAt hI).comp continuous_fst.continuousAt
  have hG := ((hg _ (Ioo_subset_Icc_self hx)).continuousAt hI).comp continuous_fst.continuousAt
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hx),
    hF.eventually_lt continuous_snd.continuousAt hl,
    continuous_snd.continuousAt.eventually_lt hG hu] with w hw hwl hwu using ⟨hw, hwl, hwu⟩

/-- **Closed bounds for a region between graphs.** Let $a\le b$ and let $f,g$ be real-valued and
continuous on $[a,b]$. If $(x,y)$ belongs to the closure of the planar region defined by
$a<x<b$ and $f(x)<y<g(x)$, then $a\le x\le b$ and $f(x)\le y\le g(x)$. No order between $f$
and $g$ outside the region is required.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Proposition
10.5.8, p. 126. The closure inclusion is derived here for its region, without assuming strict
separation throughout the parameter interval. -/
theorem closure_subset_closed_strip (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) : closure (regionBetween f g (Ioo a b)) ⊆
      {z : ℝ × ℝ | z.1 ∈ Icc a b ∧ f z.1 ≤ z.2 ∧ z.2 ≤ g z.1} := by
  let F := IccExtend hab ((Icc a b).domRestrict f)
  let G := IccExtend hab ((Icc a b).domRestrict g)
  have hF : Continuous F := continuous_IccExtend_iff.mpr hf.domRestrict
  have hG : Continuous G := continuous_IccExtend_iff.mpr hg.domRestrict
  have eF {x : ℝ} (hx : x ∈ Icc a b) : F x = f x := IccExtend_of_mem _ _ hx
  have eG {x : ℝ} (hx : x ∈ Icc a b) : G x = g x := IccExtend_of_mem _ _ hx
  let T := {z : ℝ × ℝ | z.1 ∈ Icc a b ∧ F z.1 ≤ z.2 ∧ z.2 ≤ G z.1}
  have hT : IsClosed T := (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_le (hF.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd (hG.comp continuous_fst)))
  have H : regionBetween f g (Ioo a b) ⊆ T := by
    rintro z ⟨hx, hl, hu⟩
    have hi := Ioo_subset_Icc_self hx
    exact ⟨hi, (eF hi).trans_le hl.le, hu.le.trans_eq (eG hi).symm⟩
  intro z hz
  obtain ⟨hx, hl, hu⟩ := closure_minimal H hT hz
  exact ⟨hx, (eF hx).symm.trans_le hl, hu.trans_eq (eG hx)⟩

/-- **Jordan measurability of a region between graphs.** Suppose $a\le b$ and $f,g$ are
continuous real functions on $[a,b]$. The open planar region $a<x<b$, $f(x)<y<g(x)$ is bounded
and its boundary has two-dimensional Lebesgue measure zero. Fibres where $g(x)\le f(x)$
are empty, and the whole region may be empty.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Proposition
10.5.8, p. 126, with the boundary characterization in Proposition 10.5.1, p. 123. The source
assumes $f<g$ on $(a,b)$; the version with crossing or touching graphs is derived here. -/
theorem isBounded_and_null_frontier (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) : IsBounded (regionBetween f g (Ioo a b)) ∧
    volume (frontier (regionBetween f g (Ioo a b))) = 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  constructor
  · apply (isCompact_Icc.prod (isCompact_Icc (a := -C) (b := D))).isBounded.subset
    rintro z ⟨hx, hl, hu⟩
    have hi := Ioo_subset_Icc_self hx
    exact ⟨hi, (abs_le.mp (hC _ hi)).1.trans hl.le, hu.le.trans (abs_le.mp (hD _ hi)).2⟩
  · rw [Measure.volume_eq_prod ℝ ℝ]
    apply Measure.measure_prod_null_of_ae_null isClosed_frontier.measurableSet
    have hends : ∀ᵐ x : ℝ ∂volume, x ∉ ({a, b} : Set ℝ) :=
      compl_mem_ae_iff.mpr (((finite_singleton b).insert a).measure_zero _)
    filter_upwards [hends] with x hx
    apply measure_mono_null (t := {f x, g x}) _
      (((finite_singleton (g x)).insert (f x)).measure_zero _)
    intro y hy
    have ⟨hi, hl, hu⟩ := closure_subset_closed_strip hab hf hg hy.1
    by_contra hnot
    have hxin : x ∈ Ioo a b := ⟨lt_of_le_of_ne hi.1 (fun e => hx (Or.inl e.symm)),
      lt_of_le_of_ne hi.2 (fun e => hx (Or.inr e))⟩
    have hmem : (x,y) ∈ regionBetween f g (Ioo a b) := ⟨hxin,
      lt_of_le_of_ne hl (fun e => hnot (Or.inl e.symm)),
      lt_of_le_of_ne hu (fun e => hnot (Or.inr e))⟩
    exact hy.2 ((isOpen_strip hf hg).mem_nhds hmem |> mem_interior_iff_mem_nhds.mpr)

/-- **Integration by vertical sections between two graphs.** Let $a\le b$ and $f,g$ be
continuous on $[a,b]$, with $f(x)\le g(x)$ for $a<x<b$. Let $S$ consist of $(x,y)$ satisfying
$a<x<b$ and $f(x)<y<g(x)$. If $h$ is real-valued and Lebesgue integrable on $S$, then
$\int_S h=\int_a^b\int_{f(x)}^{g(x)} h(x,y)\,dy\,dx$. All integrals are Lebesgue integrals;
a nonintegrable inner section contributes zero by convention.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Proposition
10.5.8, p. 126. The source gives a Riemann integral formula between strictly separated graphs.
The Lebesgue integral version under the explicit integrability assumption is derived here. -/
theorem integral_eq_iterated (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hfg : ∀ x ∈ Ioo a b, f x ≤ g x) {h : ℝ × ℝ → ℝ}
    (hint : IntegrableOn h (regionBetween f g (Ioo a b))) :
    (∫ z in regionBetween f g (Ioo a b), h z) = ∫ x in a..b, ∫ y in f x..g x, h (x, y) := by
  let S := regionBetween f g (Ioo a b)
  have hm : MeasurableSet S := (isOpen_strip hf hg).measurableSet
  have hprod : Integrable (S.indicator h) (volume.prod volume) := hint.integrable_indicator hm
  calc
    _ = ∫ z, S.indicator h z := (integral_indicator hm).symm
    _ = ∫ x, ∫ y, S.indicator h (x, y) := integral_prod _ hprod
    _ = ∫ x, (Ioo a b).indicator (fun x => ∫ y in f x..g x, h (x,y)) x := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ Ioo a b
      · rw [indicator_of_mem hx, intervalIntegral.integral_of_le (hfg x hx),
          ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← integral_indicator measurableSet_Ioo]
        congr 1
        funext y
        by_cases hy : y ∈ Ioo (f x) (g x)
        · simp [indicator_of_mem hy, indicator_of_mem (show (x,y) ∈ S from ⟨hx, hy⟩)]
        · simp [indicator_of_notMem hy, indicator_of_notMem (show (x,y) ∉ S from fun H => hy H.2)]
      · rw [indicator_of_notMem hx]
        simp [show (fun y => S.indicator h (x,y)) = 0 from funext fun y =>
          indicator_of_notMem (fun H : (x,y) ∈ S => hx H.1) _]
    _ = _ := by rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le hab,
        setIntegral_congr_set Ioo_ae_eq_Ioc]

end RegionBetween
