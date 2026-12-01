/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Hyperbolic areas of polygons in the upper half-plane

Mathlib equips the upper half-plane `ℍ` with the `GL(2, ℝ)`-invariant measure
`volume = dx dy / y ^ 2` (`Mathlib/Analysis/Complex/UpperHalfPlane/Measure.lean`). This file
computes the measure of regions bounded by vertical lines and semicircles centred on the real axis,
the geodesics of `ℍ`, in the position where one vertex is at `∞` or one side is vertical.

## Main definitions

* `UpperHalfPlane.regionAbove a b h`: the points `z` of `ℍ` with `a < re z < b` and
  `h (re z) < im z`.
* `UpperHalfPlane.semicircleHeight c r x = √(r ^ 2 - (x - c) ^ 2)`: the height above `x` of the
  semicircle with centre `c ∈ ℝ` and radius `|r|`.
* `UpperHalfPlane.idealPolygon xs m`: the region above the semicircles over the consecutive
  intervals `[xs i, xs (i + 1)]`, `i < m`, between the vertical lines over `xs 0` and `xs m`: when
  `xs 0 < ⋯ < xs m` and `m ≥ 1`, the ideal polygon with vertices `xs 0, …, xs m` and `∞`.

## Main results

* `UpperHalfPlane.volume_regionAbove`: for `h` measurable and positive on `(a, b)`, the area of
  `regionAbove a b h` is `∫ dx / h x` over `(a, b)`.
* `UpperHalfPlane.volume_regionAbove_semicircleHeight`: the ideal triangle with vertices `c - r`,
  `c + r` and `∞` has area `π`.
* `UpperHalfPlane.volume_regionAbove_semicircleHeight_cos`: for `α, β ≥ 0` with `α + β < π`, the
  triangle with vertices `∞`, `c + r e ^ {i (π - α)}` and `c + r e ^ {i β}` has area `π - α - β`;
  its angles at the two vertices other than `∞` are `α` and `β`
  (`UpperHalfPlane.angle_I_tangent_semicircle`). The vertex `c - r` (for `α = 0`) or `c + r` (for
  `β = 0`) may be ideal.
* `UpperHalfPlane.volume_idealPolygon`: the ideal polygon with `m + 2` vertices has area `m π`.
* `UpperHalfPlane.volume_triangle_of_vertical_side`: a triangle with a vertical side, lying to the
  right of the opposite vertex, has area `π` minus the sum of its angles, the angles being those
  between tangent vectors of its sides.

These are the area formula for hyperbolic triangles in normalised position. Every triangle can be
moved into such a position by an element of `GL(2, ℝ)`, which preserves `volume`, but that
reduction is not carried out here.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 3rd ed., Graduate Texts in Mathematics
  149, Springer, 2019, Chapter 3 (Hyperbolic Geometry), the section on hyperbolic area: the area
  of a hyperbolic triangle is `π` minus the sum of its angles, here for triangles in normalised
  position in the upper half-plane.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Real MeasureTheory Set
open scoped ENNReal

namespace UpperHalfPlane

/-- The region of `ℍ` above the graph of `h` over the interval `(a, b)`: the points `z` with
`a < re z < b` and `h (re z) < im z`. -/
def regionAbove (a b : ℝ) (h : ℝ → ℝ) : Set ℍ :=
  {z | z.re ∈ Ioo a b ∧ h z.re < z.im}

/-- The height `√(r ^ 2 - (x - c) ^ 2)` above `x` of the semicircle with centre `c ∈ ℝ` and radius
`|r|` (a geodesic of `ℍ` when `r ≠ 0`); only `r ^ 2` enters, so `r` and `-r` give the same
semicircle. Outside `[c - |r|, c + |r|]` the square root has a negative argument and the value is
`0`. -/
noncomputable def semicircleHeight (c r x : ℝ) : ℝ :=
  √(r ^ 2 - (x - c) ^ 2)

/-- The points `z` of `ℍ` with `xs 0 < re z < xs m` lying outside every semicircle over
`[xs i, xs (i + 1)]`, `i < m`. When `xs 0 < xs 1 < ⋯ < xs m` and `m ≥ 1`, this is the ideal polygon
with vertices `xs 0, …, xs m` on the real axis and `∞`; for `m = 0` it is empty. -/
def idealPolygon (xs : ℕ → ℝ) (m : ℕ) : Set ℍ :=
  {z | xs 0 < z.re ∧ z.re < xs m ∧
    ∀ i < m, ((xs (i + 1) - xs i) / 2) ^ 2 < ((xs i + xs (i + 1)) / 2 - z.re) ^ 2 + z.im ^ 2}

/-! ### Computations in coordinates -/

private lemma semicircle_deriv {c r x : ℝ} (hr : 0 < r) (hx : x ∈ Set.Ioo (c - r) (c + r)) :
    HasDerivAt (fun t => Real.arcsin ((t - c) / r)) (1 / √(r ^ 2 - (x - c) ^ 2)) x := by
  have h1 : (x - c) / r ≠ -1 := by
    intro h; rw [div_eq_iff hr.ne'] at h; linarith [hx.1]
  have h2 : (x - c) / r ≠ 1 := by
    intro h; rw [div_eq_iff hr.ne'] at h; linarith [hx.2]
  have hd := (Real.hasDerivAt_arcsin h1 h2).comp x (((hasDerivAt_id x).sub_const c).div_const r)
  convert hd using 1
  · funext t; rfl
  have hpos : 0 < r ^ 2 - (x - c) ^ 2 := by nlinarith [hx.1, hx.2]
  have hq : 1 - ((x - c) / r) ^ 2 = (r ^ 2 - (x - c) ^ 2) / r ^ 2 := by field_simp
  rw [hq, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hr.le]
  field_simp

private lemma integral_semicircle {c r : ℝ} (hr : 0 < r) :
    ∫ x in (c - r)..(c + r), 1 / √(r ^ 2 - (x - c) ^ 2) = π := by
  have hle : c - r ≤ c + r := by linarith
  have hcont : ContinuousOn (fun t => Real.arcsin ((t - c) / r)) (Set.Icc (c - r) (c + r)) :=
    (Real.continuous_arcsin.comp ((continuous_id.sub continuous_const).div_const r)).continuousOn
  have hint : IntervalIntegrable (fun x => 1 / √(r ^ 2 - (x - c) ^ 2)) volume (c - r) (c + r) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).2
      (intervalIntegral.integrableOn_deriv_of_nonneg hcont (fun x hx => semicircle_deriv hr hx)
        (fun x _ => by positivity))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont
    (fun x hx => semicircle_deriv hr hx) hint]
  rw [show (c + r - c) / r = 1 by rw [add_sub_cancel_left]; exact div_self hr.ne',
    show (c - r - c) / r = -1 by rw [show c - r - c = -r by ring, neg_div, div_self hr.ne'],
    Real.arcsin_one, Real.arcsin_neg_one]
  ring

private noncomputable def hypArea (S : Set (ℝ × ℝ)) : ℝ≥0∞ :=
  ∫⁻ p in S, ENNReal.ofReal (p.2 ^ (-2 : ℝ))

private def regionAboveR2 (a b : ℝ) (h : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ioo a b ∧ h p.1 < p.2}

private lemma measurableSet_regionAboveR2 {a b : ℝ} {h : ℝ → ℝ} (hm : Measurable h) :
    MeasurableSet (regionAboveR2 a b h) := by
  have : regionAboveR2 a b h = {p : ℝ × ℝ | a < p.1} ∩ {p | p.1 < b} ∩ {p | h p.1 < p.2} := by
    ext p; simp [regionAboveR2, and_assoc]
  rw [this]
  exact ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_const)).inter
    (measurableSet_lt (hm.comp measurable_fst) measurable_snd)

private lemma hypArea_regionAboveR2 {a b : ℝ} {h : ℝ → ℝ} (hm : Measurable h)
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < h x) :
    hypArea (regionAboveR2 a b h) = ∫⁻ x in Set.Ioo a b, ENNReal.ofReal (1 / h x) := by
  set F : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (p.2 ^ (-2 : ℝ)) with hF
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)
  have hS : MeasurableSet (regionAboveR2 a b h) := measurableSet_regionAboveR2 hm
  unfold hypArea
  rw [← lintegral_indicator hS, Measure.volume_eq_prod,
    lintegral_prod _ (hFm.indicator hS).aemeasurable,
    ← lintegral_indicator measurableSet_Ioo]
  congr 1; funext x
  by_cases hx : x ∈ Set.Ioo a b
  · rw [Set.indicator_of_mem hx]
    have : (fun y => (regionAboveR2 a b h).indicator F (x, y)) =
        (Set.Ioi (h x)).indicator (fun y => ENNReal.ofReal (y ^ (-2 : ℝ))) := by
      funext y; simp [Set.indicator_apply, regionAboveR2, hx.1, hx.2, hF]
    rw [this, lintegral_indicator measurableSet_Ioi,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by norm_num) (hpos x hx)),
      integral_Ioi_rpow_of_lt (by norm_num) (hpos x hx)]
    · congr 1; rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact Real.rpow_nonneg ((hpos x hx).le.trans (le_of_lt hy)) _
  · rw [Set.indicator_of_notMem hx]
    have : (fun y => (regionAboveR2 a b h).indicator F (x, y)) = fun _ => 0 := by
      funext y
      simp only [Set.indicator_apply, regionAboveR2, Set.mem_ofPred_eq]
      split_ifs with h'
      · exact absurd h'.1 hx
      · rfl
    rw [this, lintegral_zero]

private theorem hypArea_ideal_triangle {c r : ℝ} (hr : 0 < r) :
    hypArea (regionAboveR2 (c - r) (c + r) (fun x => √(r ^ 2 - (x - c) ^ 2))) =
      ENNReal.ofReal π := by
  rw [hypArea_regionAboveR2 (Continuous.measurable (by fun_prop))
    (fun x hx => Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2]))]
  have hle : c - r ≤ c + r := by linarith
  have hcont : ContinuousOn (fun t => Real.arcsin ((t - c) / r)) (Set.Icc (c - r) (c + r)) :=
    (Real.continuous_arcsin.comp ((continuous_id.sub continuous_const).div_const r)).continuousOn
  have hint := intervalIntegral.integrableOn_deriv_of_nonneg hcont
    (fun x hx => semicircle_deriv hr hx) (fun x _ => by positivity)
  rw [← integral_semicircle (c := c) hr, intervalIntegral.integral_of_le hle,
    integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (hint.mono_set Set.Ioo_subset_Ioc_self)]
  filter_upwards with x using by positivity

private lemma arcsin_cos {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ π) :
    Real.arcsin (Real.cos β) = π / 2 - β := by
  have := Real.arccos_eq_pi_div_two_sub_arcsin (Real.cos β)
  rw [Real.arccos_cos h0 h1] at this; linarith

private def idealPolygonR2 (m : ℕ) (xs : ℕ → ℝ) : Set (ℝ × ℝ) :=
  {p | xs 0 < p.1 ∧ p.1 < xs m ∧ 0 < p.2 ∧
    ∀ i < m, ((xs i + xs (i + 1)) / 2 - p.1) ^ 2 + p.2 ^ 2 > ((xs (i + 1) - xs i) / 2) ^ 2}

private lemma measurableSet_idealPolygonR2 (xs : ℕ → ℝ) (m : ℕ) :
    MeasurableSet (idealPolygonR2 m xs) := by
  have : idealPolygonR2 m xs = {p : ℝ × ℝ | xs 0 < p.1} ∩ {p | p.1 < xs m} ∩ {p | 0 < p.2} ∩
      ⋂ i ∈ Finset.range m, {p : ℝ × ℝ | ((xs i + xs (i + 1)) / 2 - p.1) ^ 2 + p.2 ^ 2 >
        ((xs (i + 1) - xs i) / 2) ^ 2} := by
    ext p; simp [idealPolygonR2, and_assoc]
  rw [this]
  exact (((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_const)).inter
    (measurableSet_lt measurable_const measurable_snd)).inter
    (Finset.measurableSet_biInter _ fun i _ ↦ measurableSet_lt measurable_const (by fun_prop))

private noncomputable def polySemicircle (xs : ℕ → ℝ) (i : ℕ) : Set (ℝ × ℝ) :=
  regionAboveR2 ((xs i + xs (i + 1)) / 2 - (xs (i + 1) - xs i) / 2)
    ((xs i + xs (i + 1)) / 2 + (xs (i + 1) - xs i) / 2)
    (fun x => √(((xs (i + 1) - xs i) / 2) ^ 2 - (x - (xs i + xs (i + 1)) / 2) ^ 2))

private lemma polySemicircle_area {xs : ℕ → ℝ} {i : ℕ} (h : xs i < xs (i + 1)) :
    hypArea (polySemicircle xs i) = ENNReal.ofReal π :=
  hypArea_ideal_triangle (by linarith)

private lemma mem_polySemicircle {xs : ℕ → ℝ} {i : ℕ} {p : ℝ × ℝ} :
    p ∈ polySemicircle xs i ↔ (xs i < p.1 ∧ p.1 < xs (i + 1)) ∧ 0 < p.2 ∧
      ((xs (i + 1) - xs i) / 2) ^ 2 < (p.1 - (xs i + xs (i + 1)) / 2) ^ 2 + p.2 ^ 2 := by
  simp only [polySemicircle, regionAboveR2, Set.mem_ofPred_eq, Set.mem_Ioo]
  rw [show (xs i + xs (i + 1)) / 2 - (xs (i + 1) - xs i) / 2 = xs i by ring,
    show (xs i + xs (i + 1)) / 2 + (xs (i + 1) - xs i) / 2 = xs (i + 1) by ring]
  constructor
  · rintro ⟨hx, hy⟩
    have hpos : 0 < ((xs (i + 1) - xs i) / 2) ^ 2 - (p.1 - (xs i + xs (i + 1)) / 2) ^ 2 := by
      nlinarith [hx.1, hx.2]
    have hy0 : 0 < p.2 := lt_trans (Real.sqrt_pos.2 hpos) hy
    refine ⟨hx, hy0, ?_⟩
    have := (Real.sqrt_lt' hy0).1 hy
    linarith
  · rintro ⟨hx, hy0, hc⟩
    refine ⟨hx, (Real.sqrt_lt' hy0).2 (by linarith)⟩

private lemma xs_lt {m : ℕ} {xs : ℕ → ℝ} (hxs : ∀ i < m, xs i < xs (i + 1)) {j k : ℕ} (hjk : j < k)
    (hk : k ≤ m) : xs j < xs k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with h | h
    · exact (ih h (by omega)).trans (hxs k (by omega))
    · rw [h]; exact hxs k (by omega)

private lemma xs_le {m : ℕ} {xs : ℕ → ℝ} (hxs : ∀ i < m, xs i < xs (i + 1)) {j k : ℕ} (hjk : j ≤ k)
    (hk : k ≤ m) : xs j ≤ xs k := by
  rcases eq_or_lt_of_le hjk with h | h
  · rw [h]
  · exact (xs_lt hxs h hk).le

private theorem hypArea_idealPolygonR2 {m : ℕ} {xs : ℕ → ℝ} (hxs : ∀ i < m, xs i < xs (i + 1)) :
    hypArea (idealPolygonR2 m xs) = ENNReal.ofReal (m * π) := by
  have hpi := pi_pos
  set μ := (volume : Measure (ℝ × ℝ)).withDensity fun p => ENNReal.ofReal (p.2 ^ (-2 : ℝ))
  have hareaμ : ∀ S, MeasurableSet S → hypArea S = μ S := fun S hS => by
    rw [hypArea, withDensity_apply _ hS]
  have hmS : ∀ i, MeasurableSet (polySemicircle xs i) := fun i ↦
    measurableSet_regionAboveR2 (Continuous.measurable (by fun_prop))
  have hmP : MeasurableSet (idealPolygonR2 m xs) := measurableSet_idealPolygonR2 xs m
  set N : Set (ℝ × ℝ) := ⋃ i ∈ Finset.range (m + 1), {p | p.1 = xs i}
  have hN : μ N = 0 := by
    apply withDensity_absolutelyContinuous
    apply (measure_biUnion_null_iff (Finset.range (m + 1)).countable_toSet).2
    intro i _
    have : {p : ℝ × ℝ | p.1 = xs i} = {xs i} ×ˢ Set.univ := by ext p; simp
    rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  -- each ideal triangle `polySemicircle xs i` is contained in the polygon
  have hsub2 : ∀ i < m, polySemicircle xs i ⊆ idealPolygonR2 m xs := by
    intro i hi p hp
    rw [mem_polySemicircle] at hp
    obtain ⟨⟨hx1, hx2⟩, hy, hc⟩ := hp
    refine ⟨lt_of_le_of_lt (xs_le hxs (Nat.zero_le i) hi.le) hx1,
      lt_of_lt_of_le hx2 (xs_le hxs (by omega) (le_refl m)), hy, fun j hj => ?_⟩
    rcases lt_trichotomy j i with hji | hji | hji
    · have : xs (j + 1) ≤ xs i := xs_le hxs (by omega) hi.le
      have : xs j < xs (j + 1) := hxs j hj
      nlinarith
    · subst hji; nlinarith
    · have : xs (i + 1) ≤ xs j := xs_le hxs (by omega) hj.le
      have : xs j < xs (j + 1) := hxs j hj
      nlinarith
  -- up to the null set `N` of vertical lines, the triangles cover the polygon
  have hsub1 : idealPolygonR2 m xs ⊆ (⋃ i ∈ Finset.range m, polySemicircle xs i) ∪ N := by
    rintro p ⟨h0, hm, hy, hc⟩
    have hex : ∃ k, p.1 < xs (k + 1) ∨ m ≤ k := ⟨m, Or.inr le_rfl⟩
    classical
    let k := Nat.find hex
    have hk := Nat.find_spec hex
    have hkmin : ∀ j < k, ¬ (p.1 < xs (j + 1) ∨ m ≤ j) := fun j hj => Nat.find_min hex hj
    have hkm : k < m := by
      by_contra hkm; push Not at hkm
      rcases Nat.eq_zero_or_pos m with h0' | hpos
      · subst h0'; linarith
      · have := hkmin (m - 1) (by omega)
        push Not at this
        rw [Nat.sub_add_cancel hpos] at this; linarith [this.1]
    have hlt : p.1 < xs (k + 1) := hk.resolve_right (by omega)
    have hge : xs k ≤ p.1 := by
      rcases Nat.eq_zero_or_pos k with h0' | hpos
      · rw [h0']; exact h0.le
      · have := hkmin (k - 1) (by omega)
        push Not at this
        rw [Nat.sub_add_cancel hpos] at this; exact this.1
    rcases eq_or_lt_of_le hge with he | hlt'
    · right; exact Set.mem_biUnion (Finset.mem_range.2 (by omega)) he.symm
    · left
      refine Set.mem_biUnion (Finset.mem_range.2 hkm) ?_
      rw [mem_polySemicircle]
      exact ⟨⟨hlt', hlt⟩, hy, by have := hc k hkm; nlinarith⟩
  have hdisj : (↑(Finset.range m) : Set ℕ).PairwiseDisjoint (polySemicircle xs) := by
    intro i hi j hj hij
    rw [Function.onFun, Set.disjoint_left]
    intro p hpi hpj
    rw [mem_polySemicircle] at hpi hpj
    have hi' := Finset.mem_range.1 hi; have hj' := Finset.mem_range.1 hj
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have := xs_le hxs (Nat.succ_le_of_lt h) hj'.le; linarith [hpi.1.2, hpj.1.1]
    · have := xs_le hxs (Nat.succ_le_of_lt h) hi'.le; linarith [hpj.1.2, hpi.1.1]
  have hU : μ (⋃ i ∈ Finset.range m, polySemicircle xs i) = ENNReal.ofReal (m * π) := by
    rw [measure_biUnion_finset hdisj (fun i _ => hmS i)]
    rw [Finset.sum_congr rfl (fun i hi => by
      rw [← hareaμ _ (hmS i), polySemicircle_area (hxs i (Finset.mem_range.1 hi))])]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
  rw [hareaμ _ hmP]
  apply le_antisymm
  · calc μ (idealPolygonR2 m xs) ≤ μ ((⋃ i ∈ Finset.range m, polySemicircle xs i) ∪ N) :=
          measure_mono hsub1
      _ ≤ μ (⋃ i ∈ Finset.range m, polySemicircle xs i) + μ N := measure_union_le _ _
      _ = _ := by rw [hN, add_zero, hU]
  · rw [← hU]
    exact measure_mono (Set.iUnion₂_subset fun i hi => hsub2 i (Finset.mem_range.1 hi))

private def toR2 (z : ℍ) : ℝ × ℝ := (z.re, z.im)

private theorem hypArea_eq_volume {s : Set ℍ} (hs : MeasurableSet s) :
    hypArea (toR2 '' s) = volume s := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  have hA : MeasurableSet (((↑) : ℍ → ℂ) '' s) := measurableEmbedding_coe.measurableSet_image.2 hs
  have himg : toR2 '' s = Complex.measurableEquivRealProd.symm ⁻¹' (((↑) : ℍ → ℂ) '' s) := by
    ext p; constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, by apply Complex.ext <;> simp [toR2, Complex.measurableEquivRealProd]⟩
    · rintro ⟨z, hz, hzp⟩
      refine ⟨z, hz, ?_⟩
      have := congrArg Complex.measurableEquivRealProd hzp
      simp [Complex.measurableEquivRealProd] at this
      simp [toR2, ← this]
  rw [himg, hypArea]
  have hmp := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have hf : Measurable fun z : ℂ => ENNReal.ofReal (z.im ^ (-2 : ℝ)) :=
    ENNReal.measurable_ofReal.comp (Complex.measurable_im.pow_const _)
  have := hmp.setLIntegral_comp_preimage hA hf
  have e1 : ∀ p : ℝ × ℝ, (Complex.measurableEquivRealProd.symm p).im = p.2 := fun p => rfl
  simp only [e1] at this
  rw [this]
  apply setLIntegral_congr_fun hA
  rintro _ ⟨z, -, rfl⟩
  have hz := z.im_pos
  simp only [UpperHalfPlane.coe_im]
  rw [Real.nnNorm_of_nonneg hz.le]
  rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  push_cast
  rw [ENNReal.ofReal_eq_coe_nnreal]
  · congr 1
    ext; simp [zpow_neg, one_div]
  · positivity

private theorem hypArea_two_thirds_general {c r α β : ℝ} (hr : 0 < r) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β < π) :
    hypArea (regionAboveR2 (c - r * Real.cos α) (c + r * Real.cos β) (semicircleHeight c r)) =
      ENNReal.ofReal (π - α - β) := by
  have hpi := pi_pos
  have hlt : -Real.cos α < Real.cos β := by
    rw [← Real.cos_pi_sub]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hβ (by linarith) (by linarith)
  have hb1 : Real.cos β ≤ 1 := Real.cos_le_one β
  have ha1 : Real.cos α ≤ 1 := Real.cos_le_one α
  have hlt' : c - r * Real.cos α < c + r * Real.cos β := by nlinarith
  have hin : ∀ x ∈ Set.Ioo (c - r * Real.cos α) (c + r * Real.cos β),
      x ∈ Set.Ioo (c - r) (c + r) :=
    fun x hx => ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hcA : Continuous (semicircleHeight c r) := by unfold semicircleHeight; fun_prop
  rw [hypArea_regionAboveR2 (h := semicircleHeight c r) hcA.measurable
    (fun x hx => Real.sqrt_pos.2 (by
    have := hin x hx; nlinarith [this.1, this.2]))]
  -- as in `integral_semicircle`, the derivative is only needed on the open interval, so the
  -- endpoints may be the ideal points `c - r` and `c + r`
  have hcont : ContinuousOn (fun t => Real.arcsin ((t - c) / r))
      (Set.Icc (c - r * Real.cos α) (c + r * Real.cos β)) :=
    (Real.continuous_arcsin.comp ((continuous_id.sub continuous_const).div_const r)).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo (c - r * Real.cos α) (c + r * Real.cos β),
      HasDerivAt (fun t => Real.arcsin ((t - c) / r)) (1 / semicircleHeight c r x) x :=
    fun x hx => semicircle_deriv hr (hin x hx)
  have hint : IntegrableOn (fun x : ℝ => 1 / semicircleHeight c r x)
      (Set.Ioc (c - r * Real.cos α) (c + r * Real.cos β)) volume :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv
      (fun x _ => by unfold semicircleHeight; positivity)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt'.le hcont hderiv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlt'.le).2 hint)
  rw [intervalIntegral.integral_of_le hlt'.le, integral_Ioc_eq_integral_Ioo] at hFTC
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.mono_set Set.Ioo_subset_Ioc_self)]
  · rw [hFTC, show (c + r * Real.cos β - c) / r = Real.cos β by field_simp; ring,
      show (c - r * Real.cos α - c) / r = -Real.cos α by field_simp; ring,
      arcsin_cos hβ (by linarith), Real.arcsin_neg, arcsin_cos hα (by linarith)]
    congr 1; ring
  · filter_upwards with x using by unfold semicircleHeight; positivity

/-- In the configuration of `volume_triangle_of_vertical_side`, the centre of the first semicircle
lies to the left of that of the second. -/
private theorem centre_lt_of_vertical_side {c₁ r₁ α₁ β₁ c₂ r₂ α₂ β₂ : ℝ}
    (hr₁ : 0 < r₁) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (h₁ : α₁ + β₁ < π)
    (hAx : c₁ - r₁ * Real.cos α₁ = c₂ - r₂ * Real.cos α₂)
    (hAy : r₁ * Real.sin α₁ = r₂ * Real.sin α₂)
    (hBC : c₁ + r₁ * Real.cos β₁ = c₂ + r₂ * Real.cos β₂)
    (hCB : r₁ * Real.sin β₁ < r₂ * Real.sin β₂) : c₁ < c₂ := by
  have hpi := pi_pos
  set xA := c₁ - r₁ * Real.cos α₁
  set xB := c₁ + r₁ * Real.cos β₁
  set D : ℝ → ℝ := fun x => (r₂ ^ 2 - (x - c₂) ^ 2) - (r₁ ^ 2 - (x - c₁) ^ 2) with hD
  have hDaff : ∀ x, D x = D xA + (x - xA) * (2 * (c₂ - c₁)) := by
    intro x; simp only [hD]; ring
  have hDA : D xA = 0 := by
    simp only [hD, xA]
    rw [show c₁ - r₁ * Real.cos α₁ - c₂ = -(r₂ * Real.cos α₂) by linarith,
      show c₁ - r₁ * Real.cos α₁ - c₁ = -(r₁ * Real.cos α₁) by ring]
    have e1 := Real.sin_sq_add_cos_sq α₁; have e2 := Real.sin_sq_add_cos_sq α₂
    have : (r₁ * Real.sin α₁) ^ 2 = (r₂ * Real.sin α₂) ^ 2 := by rw [hAy]
    nlinarith
  have hDB : 0 < D xB := by
    simp only [hD, xB]
    rw [show c₁ + r₁ * Real.cos β₁ - c₂ = r₂ * Real.cos β₂ by linarith,
      show c₁ + r₁ * Real.cos β₁ - c₁ = r₁ * Real.cos β₁ by ring]
    have e1 := Real.sin_sq_add_cos_sq β₁; have e2 := Real.sin_sq_add_cos_sq β₂
    have hs1 : 0 < r₁ * Real.sin β₁ := mul_pos hr₁ (Real.sin_pos_of_pos_of_lt_pi hβ₁ (by linarith))
    have : (r₁ * Real.sin β₁) ^ 2 < (r₂ * Real.sin β₂) ^ 2 := by nlinarith
    nlinarith
  have hxAB : xA < xB := by
    have hlt : -Real.cos α₁ < Real.cos β₁ := by
      rw [← Real.cos_pi_sub]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hβ₁.le (by linarith) (by linarith)
    simp only [xA, xB]; nlinarith
  have := hDaff xB; rw [hDA, zero_add] at this
  by_contra hneg; push Not at hneg
  have : (xB - xA) * (2 * (c₂ - c₁)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith

/-- In the configuration of `volume_triangle_of_vertical_side`, the hypotheses force `α₂ < α₁`:
with `y = r₁ sin α₁ = r₂ sin α₂ > 0`, `r₁ r₂ sin (α₁ - α₂) = y (c₂ - c₁) > 0`, and
`α₁ - α₂ ∈ (-π, π)`. -/
private theorem alpha_lt_of_vertical_side {c₁ r₁ α₁ β₁ c₂ r₂ α₂ β₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (h₁ : α₁ + β₁ < π) (h₂ : α₂ + β₂ < π)
    (hAx : c₁ - r₁ * Real.cos α₁ = c₂ - r₂ * Real.cos α₂)
    (hAy : r₁ * Real.sin α₁ = r₂ * Real.sin α₂)
    (hBC : c₁ + r₁ * Real.cos β₁ = c₂ + r₂ * Real.cos β₂)
    (hCB : r₁ * Real.sin β₁ < r₂ * Real.sin β₂) : α₂ < α₁ := by
  have hpi := pi_pos
  have hc := centre_lt_of_vertical_side hr₁ hα₁ hβ₁ h₁ hAx hAy hBC hCB
  have hy : 0 < r₁ * Real.sin α₁ := mul_pos hr₁ (Real.sin_pos_of_pos_of_lt_pi hα₁ (by linarith))
  have hsin : r₁ * r₂ * Real.sin (α₁ - α₂) = (r₁ * Real.sin α₁) * (c₂ - c₁) := by
    have e1 : r₂ * Real.cos α₂ = c₂ - c₁ + r₁ * Real.cos α₁ := by linarith
    have e2 : r₁ * r₂ * Real.sin (α₁ - α₂) =
        (r₁ * Real.sin α₁) * (r₂ * Real.cos α₂) - (r₁ * Real.cos α₁) * (r₂ * Real.sin α₂) := by
      rw [Real.sin_sub]; ring
    rw [e2, e1, ← hAy]; ring
  have hpos : 0 < Real.sin (α₁ - α₂) := by
    have h := mul_pos hy (sub_pos.2 hc)
    rw [← hsin] at h
    exact pos_of_mul_pos_right h (mul_pos hr₁ hr₂).le
  by_contra hle; push Not at hle
  have : Real.sin (α₁ - α₂) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
  linarith

private theorem hypArea_triangle_of_vertical_side {c₁ r₁ α₁ β₁ c₂ r₂ α₂ β₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (h₁ : α₁ + β₁ < π) (h₂ : α₂ + β₂ < π)
    (hAx : c₁ - r₁ * Real.cos α₁ = c₂ - r₂ * Real.cos α₂)
    (hAy : r₁ * Real.sin α₁ = r₂ * Real.sin α₂)
    (hBC : c₁ + r₁ * Real.cos β₁ = c₂ + r₂ * Real.cos β₂)
    (hCB : r₁ * Real.sin β₁ < r₂ * Real.sin β₂) :
    hypArea (regionAboveR2 (c₁ - r₁ * Real.cos α₁) (c₁ + r₁ * Real.cos β₁)
        (semicircleHeight c₁ r₁) \
      regionAboveR2 (c₂ - r₂ * Real.cos α₂) (c₂ + r₂ * Real.cos β₂) (semicircleHeight c₂ r₂)) =
      ENNReal.ofReal (π - (α₁ - α₂) - β₁ - (π - β₂)) := by
  have hpi := pi_pos
  set R1 := regionAboveR2 (c₁ - r₁ * Real.cos α₁) (c₁ + r₁ * Real.cos β₁) (semicircleHeight c₁ r₁)
  set R2 := regionAboveR2 (c₂ - r₂ * Real.cos α₂) (c₂ + r₂ * Real.cos β₂) (semicircleHeight c₂ r₂)
  set xA := c₁ - r₁ * Real.cos α₁
  set xB := c₁ + r₁ * Real.cos β₁
  -- over `(xA, xB]`, the semicircle through `A` and `C` is above the one through `A` and `B`
  set D : ℝ → ℝ := fun x => (r₂ ^ 2 - (x - c₂) ^ 2) - (r₁ ^ 2 - (x - c₁) ^ 2) with hD
  have hDaff : ∀ x, D x = D xA + (x - xA) * (2 * (c₂ - c₁)) := by
    intro x; simp only [hD]; ring
  have hDA : D xA = 0 := by
    simp only [hD, xA]
    rw [show c₁ - r₁ * Real.cos α₁ - c₂ = -(r₂ * Real.cos α₂) by linarith,
      show c₁ - r₁ * Real.cos α₁ - c₁ = -(r₁ * Real.cos α₁) by ring]
    have e1 := Real.sin_sq_add_cos_sq α₁; have e2 := Real.sin_sq_add_cos_sq α₂
    have : (r₁ * Real.sin α₁) ^ 2 = (r₂ * Real.sin α₂) ^ 2 := by rw [hAy]
    nlinarith
  have hDB : 0 < D xB := by
    simp only [hD, xB]
    rw [show c₁ + r₁ * Real.cos β₁ - c₂ = r₂ * Real.cos β₂ by linarith,
      show c₁ + r₁ * Real.cos β₁ - c₁ = r₁ * Real.cos β₁ by ring]
    have e1 := Real.sin_sq_add_cos_sq β₁; have e2 := Real.sin_sq_add_cos_sq β₂
    have hs1 : 0 < r₁ * Real.sin β₁ := mul_pos hr₁ (Real.sin_pos_of_pos_of_lt_pi hβ₁ (by linarith))
    have : (r₁ * Real.sin β₁) ^ 2 < (r₂ * Real.sin β₂) ^ 2 := by nlinarith
    nlinarith
  have hxAB : xA < xB := by
    have hlt : -Real.cos α₁ < Real.cos β₁ := by
      rw [← Real.cos_pi_sub]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hβ₁.le (by linarith) (by linarith)
    simp only [xA, xB]; nlinarith
  have hDpos : ∀ x, xA < x → x ≤ xB → 0 < D x := by
    intro x h1 h2
    rw [hDaff, hDA, zero_add]
    have := hDaff xB; rw [hDA, zero_add] at this
    have hslope : 0 < 2 * (c₂ - c₁) := by
      by_contra hneg; push Not at hneg
      have : (xB - xA) * (2 * (c₂ - c₁)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
      linarith
    exact mul_pos (by linarith) hslope
  have hsub : R2 ⊆ R1 := by
    rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, hy⟩
    simp only at hx1 hx2 hy
    have hx1' : xA < x := by rw [hAx]; exact hx1
    have hx2' : x < xB := by rw [hBC]; exact hx2
    refine ⟨⟨hx1', hx2'⟩, lt_of_le_of_lt ?_ hy⟩
    change semicircleHeight c₁ r₁ x ≤ semicircleHeight c₂ r₂ x
    unfold semicircleHeight
    apply Real.sqrt_le_sqrt
    have := hDpos x hx1' hx2'.le
    simp only [hD] at this; linarith
  set μ := (volume : Measure (ℝ × ℝ)).withDensity fun p => ENNReal.ofReal (p.2 ^ (-2 : ℝ))
  have hareaμ : ∀ S, MeasurableSet S → hypArea S = μ S := fun S hS => by
    rw [hypArea, withDensity_apply _ hS]
  have hmR : ∀ (a b c r : ℝ), MeasurableSet (regionAboveR2 a b (semicircleHeight c r)) :=
    fun _ _ _ _ ↦ measurableSet_regionAboveR2 (Continuous.measurable (by
      unfold semicircleHeight; fun_prop))
  have hA1 := hypArea_two_thirds_general (c := c₁) hr₁ hα₁.le hβ₁.le h₁
  have hA2 := hypArea_two_thirds_general (c := c₂) hr₂ hα₂.le hβ₂.le h₂
  rw [hareaμ _ (hmR _ _ _ _)] at hA1 hA2
  rw [hareaμ _ ((hmR _ _ _ _).diff (hmR _ _ _ _)),
    measure_sdiff hsub (hmR _ _ _ _).nullMeasurableSet
    (by rw [hA2]; exact ENNReal.ofReal_ne_top), hA1, hA2,
    ← ENNReal.ofReal_sub _ (by linarith)]
  congr 1; ring

private theorem angles_triangle_of_vertical_side {α₁ α₂ β₁ β₂ : ℝ} (hα₂ : 0 < α₂) (hα₁₂ : α₂ < α₁)
    (hα₁ : α₁ < π) (hβ₁ : 0 < β₁) (hβ₁' : β₁ < π) (hβ₂ : 0 < β₂) (hβ₂' : β₂ < π) :
    InnerProductGeometry.angle (-(Complex.I * Complex.exp (((π - α₁) : ℝ) * Complex.I)))
        (-(Complex.I * Complex.exp (((π - α₂) : ℝ) * Complex.I))) = α₁ - α₂ ∧
      InnerProductGeometry.angle Complex.I (Complex.I * Complex.exp (β₁ * Complex.I)) = β₁ ∧
      InnerProductGeometry.angle (-Complex.I) (Complex.I * Complex.exp (β₂ * Complex.I)) =
        π - β₂ := by
  have hpi := pi_pos
  have hne : ∀ t : ℝ, -(Complex.I * Complex.exp (t * Complex.I)) ≠ 0 :=
    fun t => neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))
  refine ⟨?_, ?_, ?_⟩
  · have heq : -(Complex.I * Complex.exp (((π - α₁) : ℝ) * Complex.I)) /
        -(Complex.I * Complex.exp (((π - α₂) : ℝ) * Complex.I)) =
        Complex.exp (((α₂ - α₁) : ℝ) * Complex.I) := by
      rw [neg_div_neg_eq, mul_div_mul_left _ _ Complex.I_ne_zero, ← Complex.exp_sub]
      congr 1; push_cast; ring
    rw [Complex.angle_eq_abs_arg (hne _) (hne _), heq, Complex.arg_exp_mul_I,
      (toIocMod_eq_self _).2, abs_of_neg (by linarith)]
    · ring
    · exact ⟨by linarith, by linarith⟩
  · rw [Complex.angle_eq_abs_arg Complex.I_ne_zero
      (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)),
      div_mul_eq_div_div, div_self Complex.I_ne_zero, one_div, ← Complex.exp_neg, ← neg_mul,
      ← Complex.ofReal_neg, Complex.arg_exp_mul_I, (toIocMod_eq_self _).2, abs_neg, abs_of_pos hβ₁]
    exact ⟨by linarith, by linarith⟩
  · have heq : -Complex.I / (Complex.I * Complex.exp (β₂ * Complex.I)) =
        Complex.exp (((π - β₂) : ℝ) * Complex.I) := by
      rw [neg_div, div_mul_eq_div_div, div_self Complex.I_ne_zero, one_div, ← Complex.exp_neg,
        show (((π - β₂) : ℝ) : ℂ) * Complex.I = π * Complex.I + -((β₂ : ℂ) * Complex.I) by
          push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    rw [Complex.angle_eq_abs_arg (neg_ne_zero.2 Complex.I_ne_zero)
      (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)), heq, Complex.arg_exp_mul_I,
      (toIocMod_eq_self _).2, abs_of_pos (by linarith)]
    exact ⟨by linarith, by linarith⟩

/-! ### Transfer to `ℍ` -/

private lemma toR2_injective : Function.Injective toR2 := fun _ _ h ↦
  UpperHalfPlane.ext (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

private lemma measurable_toR2 : Measurable toR2 :=
  (Complex.measurable_re.comp measurable_coe).prodMk (Complex.measurable_im.comp measurable_coe)

private lemma measurableSet_regionAbove {a b : ℝ} {h : ℝ → ℝ} (hm : Measurable h) :
    MeasurableSet (regionAbove a b h) :=
  measurable_toR2 (measurableSet_regionAboveR2 (a := a) (b := b) hm)

private lemma toR2_image_regionAbove {a b : ℝ} {h : ℝ → ℝ} (hpos : ∀ x ∈ Ioo a b, 0 < h x) :
    toR2 '' regionAbove a b h = regionAboveR2 a b h := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hp
    exact ⟨⟨⟨p.1, p.2⟩, (hpos _ hp.1).trans hp.2⟩, hp, rfl⟩

private lemma semicircleHeight_pos {c r x : ℝ} (hx : x ∈ Ioo (c - r) (c + r)) :
    0 < semicircleHeight c r x :=
  Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2])

/-- **Area above a graph.** Let `h : ℝ → ℝ` be measurable and positive on `(a, b)`. Then the
hyperbolic area of the region of `ℍ` above the graph of `h` over `(a, b)` is `∫ dx / h x` over
`(a, b)`. -/
theorem volume_regionAbove {a b : ℝ} {h : ℝ → ℝ} (hm : Measurable h)
    (hpos : ∀ x ∈ Ioo a b, 0 < h x) :
    volume (regionAbove a b h) = ∫⁻ x in Ioo a b, ENNReal.ofReal (1 / h x) := by
  rw [← hypArea_eq_volume (measurableSet_regionAbove hm), toR2_image_regionAbove hpos,
    hypArea_regionAboveR2 hm hpos]

/-- **Ideal triangles with a vertex at `∞` have area `π`.** For `r > 0`, the ideal triangle with
vertices `c - r`, `c + r` and `∞`, the region of `ℍ` above the semicircle with centre `c` and
radius `r`, has hyperbolic area `π`. -/
theorem volume_regionAbove_semicircleHeight {c r : ℝ} (hr : 0 < r) :
    volume (regionAbove (c - r) (c + r) (semicircleHeight c r)) = ENNReal.ofReal π := by
  have hc : Continuous (semicircleHeight c r) := by unfold semicircleHeight; fun_prop
  rw [← hypArea_eq_volume (measurableSet_regionAbove hc.measurable),
    toR2_image_regionAbove fun x hx ↦ semicircleHeight_pos hx]
  exact hypArea_ideal_triangle hr

/-- **Triangles with a vertex at `∞`.** Let `r > 0` and `α, β ≥ 0` with `α + β < π`. The triangle
with vertices `∞`, `c + r e ^ {i (π - α)}` and `c + r e ^ {i β}`, bounded by the vertical lines
over `c - r cos α` and `c + r cos β` and the semicircle with centre `c` and radius `r`, has
hyperbolic area `π - α - β`. Its angles at the two vertices other than `∞` are `α` and `β`
(`UpperHalfPlane.angle_I_tangent_semicircle`). For `α = 0` or `β = 0` the corresponding vertex
`c - r` or `c + r` is ideal, so this includes the triangles with two ideal vertices, and for
`α = β = 0` it is the ideal triangle of `UpperHalfPlane.volume_regionAbove_semicircleHeight`. -/
theorem volume_regionAbove_semicircleHeight_cos {c r α β : ℝ} (hr : 0 < r) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hαβ : α + β < π) :
    volume (regionAbove (c - r * Real.cos α) (c + r * Real.cos β) (semicircleHeight c r)) =
      ENNReal.ofReal (π - α - β) := by
  have hc : Continuous (semicircleHeight c r) := by unfold semicircleHeight; fun_prop
  have ha1 : Real.cos α ≤ 1 := Real.cos_le_one α
  have hb1 : Real.cos β ≤ 1 := Real.cos_le_one β
  rw [← hypArea_eq_volume (measurableSet_regionAbove hc.measurable),
    toR2_image_regionAbove fun x hx ↦
      semicircleHeight_pos ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩]
  exact hypArea_two_thirds_general hr hα hβ hαβ

/-- **The angles of a triangle with a vertex at `∞`.** Let `α, β ≥ 0` with `α + β < π`. The angle
between the upward vertical direction `i` and `i e ^ {i β}` is `β`, and the angle between `i` and
`-(i e ^ {i (π - α)})` is `α`. For a semicircle with centre `c ∈ ℝ` and radius `r > 0`, these
are the directions of the semicircle at `c + r e ^ {i β}` and at `c + r e ^ {i (π - α)}`, so `β`
and `α` are the angles at these vertices of the triangle in
`UpperHalfPlane.volume_regionAbove_semicircleHeight_cos`. -/
theorem angle_I_tangent_semicircle {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β < π) :
    InnerProductGeometry.angle Complex.I (Complex.I * Complex.exp (β * Complex.I)) = β ∧
      InnerProductGeometry.angle Complex.I
        (-(Complex.I * Complex.exp (((π - α) : ℝ) * Complex.I))) = α := by
  have hpi := pi_pos
  constructor
  · rw [Complex.angle_eq_abs_arg Complex.I_ne_zero
      (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)),
      div_mul_eq_div_div, div_self Complex.I_ne_zero, one_div, ← Complex.exp_neg, ← neg_mul,
      ← Complex.ofReal_neg, Complex.arg_exp_mul_I, (toIocMod_eq_self _).2, abs_neg,
      abs_of_nonneg hβ]
    exact ⟨by linarith, by linarith⟩
  · have hne : -(Complex.I * Complex.exp (((π - α) : ℝ) * Complex.I)) ≠ 0 :=
      neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))
    have heq : Complex.I / -(Complex.I * Complex.exp (((π - α) : ℝ) * Complex.I)) =
        Complex.exp ((α : ℝ) * Complex.I) := by
      rw [div_neg, div_mul_eq_div_div, div_self Complex.I_ne_zero, one_div, ← Complex.exp_neg,
        show -((((π - α) : ℝ) : ℂ) * Complex.I) = ((α : ℝ) : ℂ) * Complex.I - π * Complex.I by
          push_cast; ring, Complex.exp_sub, Complex.exp_pi_mul_I]
      ring
    rw [Complex.angle_eq_abs_arg Complex.I_ne_zero hne, heq, Complex.arg_exp_mul_I,
      (toIocMod_eq_self _).2, abs_of_nonneg hα]
    exact ⟨by linarith, by linarith⟩

/-- **Ideal polygons.** Let `xs 0 < xs 1 < ⋯ < xs m`. The ideal polygon with the `m + 2` vertices
`xs 0, …, xs m` and `∞` has hyperbolic area `m π`. -/
theorem volume_idealPolygon {xs : ℕ → ℝ} {m : ℕ} (hxs : ∀ i < m, xs i < xs (i + 1)) :
    volume (idealPolygon xs m) = ENNReal.ofReal (m * π) := by
  have hpre : idealPolygon xs m = toR2 ⁻¹' idealPolygonR2 m xs := by
    ext z
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨h0, h1, z.im_pos, h2⟩, fun ⟨h0, h1, _, h2⟩ ↦ ⟨h0, h1, h2⟩⟩
  have hm : MeasurableSet (idealPolygon xs m) :=
    hpre ▸ measurable_toR2 (measurableSet_idealPolygonR2 xs m)
  have himg : toR2 '' idealPolygon xs m = idealPolygonR2 m xs := by
    ext p
    constructor
    · rintro ⟨z, ⟨h0, hm, hc⟩, rfl⟩
      exact ⟨h0, hm, z.im_pos, hc⟩
    · rintro ⟨h0, hm, hy, hc⟩
      exact ⟨⟨⟨p.1, p.2⟩, hy⟩, ⟨h0, hm, hc⟩, rfl⟩
  rw [← hypArea_eq_volume hm, himg]
  exact hypArea_idealPolygonR2 hxs

/-- **Triangles with a vertical side to the right of the opposite vertex.** Let `r₁, r₂ > 0`, let
`α₁, β₁, α₂, β₂ > 0` with `α₁ + β₁ < π` and `α₂ + β₂ < π`. Suppose that
`A = c₁ + r₁ e ^ {i (π - α₁)}` equals `c₂ + r₂ e ^ {i (π - α₂)}`, so that `A` lies on both
semicircles, and that `B = c₁ + r₁ e ^ {i β₁}` and `C = c₂ + r₂ e ^ {i β₂}` have the same real
part, with `C` above `B`. The side `BC` is then vertical, and since `α₁ + β₁ < π` it lies to the
right of `A`; these hypotheses also force `α₂ < α₁`. Then the triangle `ABC` (the points between
the vertical lines over `A` and `B` that lie above the first semicircle but not above the second)
has hyperbolic area `π` minus the sum of its angles. The angles at `A`, `B` and `C` appear as the
angles between tangent vectors of the sides there: `-(i e ^ {i (π - α₁)})` and
`-(i e ^ {i (π - α₂)})` at `A`, `i` and `i e ^ {i β₁}` at `B`, and `-i` and `i e ^ {i β₂}` at
`C`. -/
theorem volume_triangle_of_vertical_side {c₁ r₁ α₁ β₁ c₂ r₂ α₂ β₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (h₁ : α₁ + β₁ < π) (h₂ : α₂ + β₂ < π)
    (hAx : c₁ - r₁ * Real.cos α₁ = c₂ - r₂ * Real.cos α₂)
    (hAy : r₁ * Real.sin α₁ = r₂ * Real.sin α₂)
    (hBC : c₁ + r₁ * Real.cos β₁ = c₂ + r₂ * Real.cos β₂)
    (hCB : r₁ * Real.sin β₁ < r₂ * Real.sin β₂) :
    volume (regionAbove (c₁ - r₁ * Real.cos α₁) (c₁ + r₁ * Real.cos β₁) (semicircleHeight c₁ r₁) \
      regionAbove (c₂ - r₂ * Real.cos α₂) (c₂ + r₂ * Real.cos β₂) (semicircleHeight c₂ r₂)) =
      ENNReal.ofReal (π -
        (InnerProductGeometry.angle (-(Complex.I * Complex.exp (((π - α₁) : ℝ) * Complex.I)))
          (-(Complex.I * Complex.exp (((π - α₂) : ℝ) * Complex.I))) +
        InnerProductGeometry.angle Complex.I (Complex.I * Complex.exp (β₁ * Complex.I)) +
        InnerProductGeometry.angle (-Complex.I) (Complex.I * Complex.exp (β₂ * Complex.I)))) := by
  have hpi := pi_pos
  have hc₁ : Continuous (semicircleHeight c₁ r₁) := by unfold semicircleHeight; fun_prop
  have hc₂ : Continuous (semicircleHeight c₂ r₂) := by unfold semicircleHeight; fun_prop
  have hcos : ∀ {α : ℝ}, 0 < α → α < π → Real.cos α < 1 := fun hα hαπ ↦ by
    rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hαπ.le hα
  have ha₁ := hcos hα₁ (by linarith); have hb₁ := hcos hβ₁ (by linarith)
  have ha₂ := hcos hα₂ (by linarith); have hb₂ := hcos hβ₂ (by linarith)
  rw [← hypArea_eq_volume ((measurableSet_regionAbove hc₁.measurable).diff
      (measurableSet_regionAbove hc₂.measurable)),
    Set.image_sdiff toR2_injective,
    toR2_image_regionAbove fun x hx ↦
      semicircleHeight_pos ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩,
    toR2_image_regionAbove fun x hx ↦
      semicircleHeight_pos ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩]
  have hα₁₂ := alpha_lt_of_vertical_side hr₁ hr₂ hα₁ hβ₁ hβ₂ h₁ h₂ hAx hAy hBC hCB
  obtain ⟨a1, a2, a3⟩ := angles_triangle_of_vertical_side hα₂ hα₁₂ (by linarith) hβ₁
    (by linarith) hβ₂ (by linarith)
  rw [hypArea_triangle_of_vertical_side hr₁ hr₂ hα₁ hβ₁ hα₂ hβ₂ h₁ h₂ hAx hAy hBC hCB,
    a1, a2, a3]
  congr 1; ring

end UpperHalfPlane
