/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The symmedian point of a triangle

In complex coordinates, signed triangle areas express the distances to the three side lines in
terms of barycentric weights. The distance-ratio condition then determines the weights up to
scale; reflection in each angle bisector identifies their point with the three symmedians.

See R. A. Johnson, *Modern Geometry*, §342.
-/

public section

open scoped ComplexConjugate RealInnerProductSpace

namespace Complex

private def cross (u v : ℂ) : ℝ := (conj u * v).im

private lemma norm_eq_abs_im_of_re_zero {z : ℂ} (h : z.re = 0) : ‖z‖ = |z.im| := by
  have hz : z = (z.im : ℂ) * I := by
    apply Complex.ext <;> simp [mul_re, mul_im, h]
  conv_lhs => rw [hz, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]

private lemma mul_sub_lineMap (a b z : ℂ) (hne : b - a ≠ 0) (r : ℝ) :
    ((z - a) / (b - a) - (r : ℂ)) * (b - a) = z - AffineMap.lineMap a b r := by
  rw [sub_mul, div_mul_cancel₀ _ hne, ← Complex.real_smul, AffineMap.lineMap_apply]
  change (z - a) - r • (b - a) = z - (r • (b - a) + a)
  abel

private lemma infDist_side_ratio (a b z : ℂ) (hne : b - a ≠ 0) :
    Metric.infDist z (affineSpan ℝ ({a, b} : Set ℂ) : Set ℂ) =
      |((z - a) / (b - a)).im| * ‖b - a‖ := by
  let w : ℂ := (z - a) / (b - a)
  have hdist (r : ℝ) : dist z (AffineMap.lineMap a b r) = ‖w - (r : ℂ)‖ * ‖b - a‖ := by
    rw [dist_eq_norm, ← mul_sub_lineMap a b z hne, norm_mul]
  apply le_antisymm
  · have h := Metric.infDist_le_dist_of_mem (x := z)
      (AffineMap.lineMap_mem_affineSpan_pair w.re a b)
    rw [hdist, norm_eq_abs_im_of_re_zero (by simp)] at h
    simpa only [sub_im, ofReal_im, sub_zero] using h
  · refine (Metric.le_infDist ⟨a, left_mem_affineSpan_pair ℝ a b⟩).2 ?_
    intro y hy
    obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
    rw [hdist]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [sub_im, ofReal_im, sub_zero] using abs_im_le_norm (w - (r : ℂ))

private lemma infDist_side (a b z : ℂ) (hne : b ≠ a) :
    Metric.infDist z (affineSpan ℝ ({a, b} : Set ℂ) : Set ℂ) =
      |cross (b - a) (z - a)| / ‖b - a‖ := by
  have hu : b - a ≠ 0 := sub_ne_zero.mpr hne
  have hn : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  rw [infDist_side_ratio a b z hu, cross, Complex.div_im, ← Complex.sq_norm]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  have hx : (z - a).im * (b - a).re - (z - a).re * (b - a).im =
      (b - a).re * (z - a).im + -(b - a).im * (z - a).re := by ring
  rw [← sub_div, hx, abs_div, abs_of_nonneg (sq_nonneg ‖b - a‖)]
  field_simp [hn]

private lemma cross_cycle (A B C : ℂ) :
    cross (C - B) (A - B) = cross (B - A) (C - A) ∧
      cross (A - C) (B - C) = cross (B - A) (C - A) := by
  simp only [cross, mul_im, conj_re, conj_im, sub_re, sub_im]
  constructor <;> ring

private lemma cross_barycentric (A B C : ℂ) (r s : ℝ) :
    let K : ℂ := A + r • (B - A) + s • (C - A)
    let Δ := cross (B - A) (C - A)
    cross (C - B) (K - B) = (1 - r - s) * Δ ∧
      cross (A - C) (K - C) = r * Δ ∧ cross (B - A) (K - A) = s * Δ := by
  dsimp only
  simp only [cross, mul_im, conj_re, conj_im, sub_re, sub_im, add_re, add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩ <;> ring

private lemma reflection_swap {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hn : u + v ≠ 0) : (Submodule.reflection (ℝ ∙ (u + v))) u = v := by
  have hsq := norm_add_sq_real u v
  have hp : 2 * ⟪u + v, u⟫ = ‖u + v‖ ^ 2 := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, hu]
    rw [hu, hv, real_inner_comm] at hsq
    linarith
  have hden : ‖u + v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
  have hhalf : ⟪u + v, u⟫ / ‖u + v‖ ^ 2 = (1 / 2 : ℝ) := by
    apply (div_eq_iff hden).2
    linarith
  rw [Submodule.reflection_singleton_apply]
  change (2 : ℕ) • ((⟪u + v, u⟫ / ‖u + v‖ ^ 2) • (u + v)) - u = v
  rw [hhalf, two_smul, ← add_smul]
  norm_num

private lemma reflection_radial_sum {u v : ℂ} (h : cross u v ≠ 0) :
    let R := Submodule.reflection (ℝ ∙ (NormedSpace.normalize u + NormedSpace.normalize v))
    R (u + v) = (‖v‖ / ‖u‖) • u + (‖u‖ / ‖v‖) • v := by
  have hu : u ≠ 0 := by
    intro hu
    exact h (by simp [cross, hu])
  have hv : v ≠ 0 := by
    intro hv
    exact h (by simp [cross, hv])
  let a := NormedSpace.normalize u
  let b := NormedSpace.normalize v
  have ha₁ : ‖a‖ = 1 := NormedSpace.norm_normalize hu
  have hb₁ : ‖b‖ = 1 := NormedSpace.norm_normalize hv
  have ha : ‖u‖ • a = u := NormedSpace.norm_smul_normalize u
  have hb : ‖v‖ • b = v := NormedSpace.norm_smul_normalize v
  have hab : a + b ≠ 0 := by
    intro he
    have hb' : b = -a := eq_neg_of_add_eq_zero_right he
    apply h
    calc
      cross u v = cross (‖u‖ • a) (‖v‖ • (-a)) := by rw [← hb', ha, hb]
      _ = 0 := by
        simp only [cross, mul_im, conj_re, conj_im, Complex.smul_re, Complex.smul_im,
          smul_eq_mul, neg_re, neg_im]
        ring
  let R := Submodule.reflection (ℝ ∙ (a + b))
  have hRa : R a = b := reflection_swap ha₁ hb₁ hab
  have hRb : R b = a := by
    rw [← hRa]
    exact Submodule.reflection_reflection _ _
  have hRu : R u = (‖u‖ / ‖v‖) • v := by
    calc
      R u = ‖u‖ • R a := by rw [← map_smul, ha]
      _ = (‖u‖ / ‖v‖) • v := by
        rw [hRa]
        simp [b, NormedSpace.normalize, div_eq_mul_inv, mul_assoc]
  have hRv : R v = (‖v‖ / ‖u‖) • u := by
    calc
      R v = ‖v‖ • R b := by rw [← map_smul, hb]
      _ = (‖v‖ / ‖u‖) • u := by
        rw [hRb]
        simp [a, NormedSpace.normalize, div_eq_mul_inv, mul_assoc]
  change R (u + v) = _
  rw [map_add, hRu, hRv, add_comm]

private lemma symmedian_displacement {u v : ℂ} (h : cross u v ≠ 0) {S : ℝ} (hS : S ≠ 0) :
    let R := Submodule.reflection (ℝ ∙ (NormedSpace.normalize u + NormedSpace.normalize v))
    (‖v‖ ^ 2 / S) • u + (‖u‖ ^ 2 / S) • v = (‖u‖ * ‖v‖ / S) • R (u + v) := by
  have hu : ‖u‖ ≠ 0 := by
    intro he
    have : u = 0 := norm_eq_zero.mp he
    exact h (by simp [cross, this])
  have hv : ‖v‖ ≠ 0 := by
    intro he
    have : v = 0 := norm_eq_zero.mp he
    exact h (by simp [cross, this])
  dsimp only
  rw [reflection_radial_sum h, smul_add, smul_smul, smul_smul]
  congr 2 <;> field_simp [hu, hv, hS]

private lemma ratio_of_area {a b z : ℂ} (hne : b ≠ a) {w Δ : ℝ} (hw : 0 ≤ w)
    (hΔ : cross (b - a) (z - a) = w * Δ) :
    Metric.infDist z (affineSpan ℝ ({a, b} : Set ℂ) : Set ℂ) / ‖b - a‖ =
      (w / ‖b - a‖ ^ 2) * |Δ| := by
  have hn : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  rw [infDist_side a b z hne, hΔ, abs_mul, abs_of_nonneg hw]
  field_simp [hn]

private lemma ratio_weights {A B C : ℂ} (hBA : B ≠ A) (hCB : C ≠ B) (hAC : A ≠ C)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ 1 - r - s) :
    let K : ℂ := A + r • (B - A) + s • (C - A)
    let Δ := |cross (B - A) (C - A)|
    Metric.infDist K (affineSpan ℝ ({B, C} : Set ℂ) : Set ℂ) / ‖C - B‖ =
      ((1 - r - s) / ‖C - B‖ ^ 2) * Δ ∧
    Metric.infDist K (affineSpan ℝ ({C, A} : Set ℂ) : Set ℂ) / ‖A - C‖ =
      (r / ‖A - C‖ ^ 2) * Δ ∧
    Metric.infDist K (affineSpan ℝ ({A, B} : Set ℂ) : Set ℂ) / ‖B - A‖ =
      (s / ‖B - A‖ ^ 2) * Δ := by
  obtain ⟨hA, hB, hC⟩ := cross_barycentric A B C r s
  exact ⟨ratio_of_area hCB ht hA, ratio_of_area hAC hr hB, ratio_of_area hBA hs hC⟩

private lemma normalized_weights_unique {a b c r s : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hS : a + b + c ≠ 0) (h₁ : (1 - r - s) / a = r / b) (h₂ : r / b = s / c) :
    r = b / (a + b + c) ∧ s = c / (a + b + c) := by
  let t := r / b
  have hr : t * b = r := div_mul_cancel₀ r hb
  have hA : t * a = 1 - r - s := by
    dsimp only [t]
    rw [← h₁, div_mul_cancel₀ _ ha]
  have hC : t * c = s := by
    dsimp only [t]
    rw [h₂, div_mul_cancel₀ _ hc]
  have hT : t * (a + b + c) = 1 := by rw [mul_add, mul_add, hr, hA, hC]; ring
  have hT' : t = 1 / (a + b + c) := (eq_div_iff hS).2 hT
  rw [hT'] at hr hC
  constructor <;> linarith [show 1 / (a + b + c) * b = b / (a + b + c) by ring,
    show 1 / (a + b + c) * c = c / (a + b + c) by ring]

/-- **The symmedian point and its side distances.** In complex coordinates, let `A, B, C` form a
noncollinear triangle, with side lengths `a = ‖C - B‖`, `b = ‖A - C‖`, and `c = ‖B - A‖`.
There is exactly one interior point `K` whose distances to the affine lines `BC, CA, AB`, divided
by `a, b, c` respectively, are equal. Here interior means the three barycentric weights are
strictly positive. The point has weights proportional to `a ^ 2, b ^ 2, c ^ 2`.

Moreover `K` lies on each symmedian: at a vertex `P` with other vertices `Q, R`, the displacement
`K - P` is a real multiple of the reflection of `(Q - P) + (R - P)` (twice the median
displacement) in the line spanned by the sum of the two unit side directions at `P`. -/
private lemma symmedian_point_complex (A B C : ℂ) (harea : (conj (B - A) * (C - A)).im ≠ 0) :
    let a := ‖C - B‖
    let b := ‖A - C‖
    let c := ‖B - A‖
    let S := a ^ 2 + b ^ 2 + c ^ 2
    let inside : ℂ → Prop := fun z ↦ ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ 0 < 1 - r - s ∧
      z = A + r • (B - A) + s • (C - A)
    let ratios : ℂ → Prop := fun z ↦
      let dA := Metric.infDist z (affineSpan ℝ ({B, C} : Set ℂ) : Set ℂ) / a
      let dB := Metric.infDist z (affineSpan ℝ ({C, A} : Set ℂ) : Set ℂ) / b
      let dC := Metric.infDist z (affineSpan ℝ ({A, B} : Set ℂ) : Set ℂ) / c
      dA = dB ∧ dB = dC
    let onSymmedian : ℂ → ℂ → ℂ → ℂ → Prop := fun K P Q R ↦
      ∃ t : ℝ, K - P = t • (Submodule.reflection
        (ℝ ∙ (NormedSpace.normalize (Q - P) + NormedSpace.normalize (R - P))))
        ((Q - P) + (R - P))
    ∃ K : ℂ, K = A + (b ^ 2 / S) • (B - A) + (c ^ 2 / S) • (C - A) ∧
      inside K ∧ ratios K ∧ (∀ z, inside z → ratios z → z = K) ∧
      onSymmedian K A B C ∧ onSymmedian K B C A ∧ onSymmedian K C A B := by
  have h : cross (B - A) (C - A) ≠ 0 := harea
  have hBA : B ≠ A := by
    intro e
    exact h (by simp [cross, e])
  have hCB : C ≠ B := by
    intro e
    obtain ⟨h₁, _⟩ := cross_cycle A B C
    rw [← h₁, e, sub_self] at h
    exact h (by simp [cross])
  have hAC : A ≠ C := by
    intro e
    exact h (by simp [cross, e])
  let a := ‖C - B‖
  let b := ‖A - C‖
  let c := ‖B - A‖
  let S := a ^ 2 + b ^ 2 + c ^ 2
  let r := b ^ 2 / S
  let s := c ^ 2 / S
  let K : ℂ := A + r • (B - A) + s • (C - A)
  have ha : 0 < a := norm_pos_iff.mpr (sub_ne_zero.mpr hCB)
  have hb : 0 < b := norm_pos_iff.mpr (sub_ne_zero.mpr hAC)
  have hc : 0 < c := norm_pos_iff.mpr (sub_ne_zero.mpr hBA)
  have hS : 0 < S := by dsimp only [S]; positivity
  have hr : 0 < r := div_pos (pow_pos hb 2) hS
  have hs : 0 < s := div_pos (pow_pos hc 2) hS
  have hw : 1 - r - s = a ^ 2 / S := by
    dsimp only [r, s]
    field_simp [hS.ne']
    dsimp only [S]
    ring
  have ht : 0 < 1 - r - s := hw ▸ div_pos (pow_pos ha 2) hS
  have hD : |cross (B - A) (C - A)| ≠ 0 := abs_ne_zero.mpr h
  have hS0 : a ^ 2 + b ^ 2 + c ^ 2 ≠ 0 := hS.ne'
  refine ⟨K, rfl, ⟨r, s, hr, hs, ht, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨dA, dB, dC⟩ := ratio_weights hBA hCB hAC hr.le hs.le ht.le
    change (Metric.infDist K (affineSpan ℝ ({B, C} : Set ℂ) : Set ℂ) / a =
        Metric.infDist K (affineSpan ℝ ({C, A} : Set ℂ) : Set ℂ) / b) ∧
      (Metric.infDist K (affineSpan ℝ ({C, A} : Set ℂ) : Set ℂ) / b =
        Metric.infDist K (affineSpan ℝ ({A, B} : Set ℂ) : Set ℂ) / c)
    rw [dA, dB, dC, hw]
    dsimp only [r, s]
    change (a ^ 2 / S / a ^ 2) * |cross (B - A) (C - A)| =
        (b ^ 2 / S / b ^ 2) * |cross (B - A) (C - A)| ∧
      (b ^ 2 / S / b ^ 2) * |cross (B - A) (C - A)| =
        (c ^ 2 / S / c ^ 2) * |cross (B - A) (C - A)|
    constructor <;> field_simp [ha.ne', hb.ne', hc.ne', hS.ne']
  · rintro z ⟨r', s', hr', hs', ht', rfl⟩ ⟨h₁, h₂⟩
    obtain ⟨dA, dB, dC⟩ := ratio_weights hBA hCB hAC hr'.le hs'.le ht'.le
    rw [dA, dB] at h₁
    rw [dB, dC] at h₂
    obtain ⟨he₁, he₂⟩ := normalized_weights_unique (pow_ne_zero 2 ha.ne')
      (pow_ne_zero 2 hb.ne') (pow_ne_zero 2 hc.ne') hS0
      (mul_right_cancel₀ hD h₁) (mul_right_cancel₀ hD h₂)
    rw [he₁, he₂]
  · refine ⟨‖B - A‖ * ‖C - A‖ / S, ?_⟩
    have hb' : b = ‖C - A‖ := norm_sub_rev A C
    have he : K - A = (‖C - A‖ ^ 2 / S) • (B - A) + (‖B - A‖ ^ 2 / S) • (C - A) := by
      dsimp only [K, r, s]
      rw [hb']
      abel
    exact he.trans (symmedian_displacement h hS.ne')
  · refine ⟨‖C - B‖ * ‖A - B‖ / S, ?_⟩
    have he : K - B = (‖A - B‖ ^ 2 / S) • (C - B) + (‖C - B‖ ^ 2 / S) • (A - B) := by
      rw [← norm_sub_rev B A]
      change K - B = (c ^ 2 / S) • (C - B) + (a ^ 2 / S) • (A - B)
      apply Complex.ext <;> simp only [K, r, s, add_re, add_im, sub_re, sub_im,
        Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
        field_simp [hS.ne'] <;> dsimp only [S] <;> ring
    exact he.trans (symmedian_displacement (by rwa [(cross_cycle A B C).1]) hS.ne')
  · refine ⟨‖A - C‖ * ‖B - C‖ / S, ?_⟩
    have he : K - C = (‖B - C‖ ^ 2 / S) • (A - C) + (‖A - C‖ ^ 2 / S) • (B - C) := by
      rw [norm_sub_rev B C]
      change K - C = (a ^ 2 / S) • (A - C) + (b ^ 2 / S) • (B - C)
      apply Complex.ext <;> simp only [K, r, s, add_re, add_im, sub_re, sub_im,
        Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
        field_simp [hS.ne'] <;> dsimp only [S] <;> ring
    exact he.trans (symmedian_displacement (by rwa [(cross_cycle A B C).2]) hS.ne')

end Complex

namespace EuclideanGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma complex_area_ne_zero {A B C : ℂ} (h : AffineIndependent ℝ ![A, B, C]) :
    (conj (B - A) * (C - A)).im ≠ 0 := by
  intro harea
  have hne := h.injective.ne (show (1 : Fin 3) ≠ 0 by decide)
  have hBA : B - A ≠ 0 := sub_ne_zero.mpr (by simpa using hne)
  let u := B - A
  let v := C - A
  have hd : u.re * v.im - u.im * v.re = 0 := by
    change (conj u * v).im = 0 at harea
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at harea
    linarith
  have hm : ∃ t : ℝ, v = t • u := by
    by_cases hu : u.re = 0
    · have hi : u.im ≠ 0 := fun e ↦ hBA (Complex.ext hu e)
      have hv : v.re = 0 := by
        rw [hu, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hd
        exact hd.resolve_left hi
      refine ⟨v.im / u.im, Complex.ext ?_ ?_⟩
      · simp [hu, hv]
      · simp [div_mul_cancel₀ _ hi]
    · refine ⟨v.re / u.re, Complex.ext ?_ ?_⟩
      · simp [div_mul_cancel₀ _ hu]
      · rw [Complex.smul_im, smul_eq_mul]
        field_simp
        linarith [hd]
  apply (affineIndependent_iff_not_collinear_set.mp h)
  rw [collinear_iff_of_mem (by simp : A ∈ ({A, B, C} : Set ℂ))]
  obtain ⟨t, ht⟩ := hm
  refine ⟨u, fun p hp ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [u]⟩
  · exact ⟨t, by rw [← ht]; simp [v]⟩

private lemma infDist_line_map (e : P ≃ᵃⁱ[ℝ] ℂ) (X Y Z : P) :
    Metric.infDist (e X) (affineSpan ℝ ({e Y, e Z} : Set ℂ) : Set ℂ) =
      Metric.infDist X (affineSpan ℝ ({Y, Z} : Set P) : Set P) := by
  let g : P →ᵃ[ℝ] ℂ := e.toAffineEquiv.toAffineMap
  have hg : (g : P → ℂ) = e := rfl
  have hs : e '' (affineSpan ℝ ({Y, Z} : Set P) : Set P) =
      (affineSpan ℝ ({e Y, e Z} : Set ℂ) : Set ℂ) := by
    rw [← hg, ← AffineSubspace.coe_map, AffineSubspace.map_span]
    simp
  rw [← hs]
  exact Metric.infDist_image e.isometry

private lemma map_reflected_median (f : V ≃ₗᵢ[ℝ] ℂ) (u v : V) :
    f ((Submodule.reflection (ℝ ∙ (NormedSpace.normalize u + NormedSpace.normalize v))) (u + v)) =
      (Submodule.reflection (ℝ ∙ (NormedSpace.normalize (f u) + NormedSpace.normalize (f v))))
        (f u + f v) := by
  have hn (x : V) : f (NormedSpace.normalize x) = NormedSpace.normalize (f x) := by
    simp [NormedSpace.normalize]
  have hdir : f (NormedSpace.normalize u + NormedSpace.normalize v) =
      NormedSpace.normalize (f u) + NormedSpace.normalize (f v) := by rw [map_add, hn, hn]
  simp only [Submodule.reflection_singleton_apply, two_nsmul, map_sub, map_add, map_smul]
  rw [← hdir, f.inner_map_map, f.inner_map_map, f.norm_map, map_add]

/-- **The symmedian point and its side distances.** In a two-dimensional real Euclidean affine
space, let `A, B, C` be affinely independent, with side lengths `a = dist C B`, `b = dist A C`,
and `c = dist B A`. There is exactly one interior point `K` whose distances to the affine lines
`BC, CA, AB`, divided by `a, b, c` respectively, are equal. Here interior means the three
barycentric weights are strictly positive. The point has weights proportional to `a², b², c²`.

Moreover `K` lies on each symmedian: at a vertex `X` with other vertices `Y, Z`, the displacement
from `X` to `K` is a real multiple of the reflection of twice the median displacement in the
line spanned by the sum of the two unit side directions at `X`. -/
lemma symmedian_point (hdim : Module.finrank ℝ V = 2) (A B C : P)
    (hABC : AffineIndependent ℝ ![A, B, C]) :
    let a := dist C B
    let b := dist A C
    let c := dist B A
    let S := a ^ 2 + b ^ 2 + c ^ 2
    let inside : P → Prop := fun X ↦ ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ 0 < 1 - r - s ∧
      X = (r • (B -ᵥ A) + s • (C -ᵥ A)) +ᵥ A
    let ratios : P → Prop := fun X ↦
      let dA := Metric.infDist X (affineSpan ℝ ({B, C} : Set P) : Set P) / a
      let dB := Metric.infDist X (affineSpan ℝ ({C, A} : Set P) : Set P) / b
      let dC := Metric.infDist X (affineSpan ℝ ({A, B} : Set P) : Set P) / c
      dA = dB ∧ dB = dC
    let onSymmedian : P → P → P → P → Prop := fun K X Y Z ↦
      ∃ t : ℝ, K -ᵥ X = t • (Submodule.reflection
        (ℝ ∙ (NormedSpace.normalize (Y -ᵥ X) + NormedSpace.normalize (Z -ᵥ X))))
        ((Y -ᵥ X) + (Z -ᵥ X))
    ∃ K : P, K = ((b ^ 2 / S) • (B -ᵥ A) + (c ^ 2 / S) • (C -ᵥ A)) +ᵥ A ∧
      inside K ∧ ratios K ∧ (∀ X, inside X → ratios X → X = K) ∧
      onSymmedian K A B C ∧ onSymmedian K B C A ∧ onSymmedian K C A B := by
  let instFD : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  let f : V ≃ₗᵢ[ℝ] ℂ :=
    (stdOrthonormalBasis ℝ V).equiv Complex.orthonormalBasisOneI (finCongr hdim)
  let e : P ≃ᵃⁱ[ℝ] ℂ := (AffineIsometryEquiv.vaddConst ℝ A).symm.trans f.toAffineIsometryEquiv
  have hI : AffineIndependent ℝ ![e A, e B, e C] := by
    have hMap : (e.toAffineEquiv.toAffineMap : P → ℂ) ∘ ![A, B, C] = ![e A, e B, e C] := by
      ext i
      fin_cases i <;> rfl
    rw [← hMap]
    exact hABC.map' e.toAffineEquiv.toAffineMap e.injective
  have hnorm (X Y : P) : ‖e X - e Y‖ = dist X Y := by
    rw [← dist_eq_norm, e.isometry.dist_eq]
  have hcoords (r s : ℝ) :
      e ((r • (B -ᵥ A) + s • (C -ᵥ A)) +ᵥ A) = e A + r • (e B - e A) + s • (e C - e A) := by
    rw [e.map_vadd, map_add, map_smul, map_smul, e.map_vsub, e.map_vsub]
    change r • (e B - e A) + s • (e C - e A) + e A = _
    abel
  have hreflect (X Y Z : P) :
      e.linearIsometryEquiv ((Submodule.reflection
        (ℝ ∙ (NormedSpace.normalize (Y -ᵥ X) + NormedSpace.normalize (Z -ᵥ X))))
        ((Y -ᵥ X) + (Z -ᵥ X))) = (Submodule.reflection
        (ℝ ∙ (NormedSpace.normalize (e Y - e X) + NormedSpace.normalize (e Z - e X))))
        ((e Y - e X) + (e Z - e X)) := by
    simpa only [AffineIsometryEquiv.map_vsub, vsub_eq_sub] using
      map_reflected_median e.linearIsometryEquiv (Y -ᵥ X) (Z -ᵥ X)
  obtain ⟨k, hk, ⟨r, s, hr, hs, hrs, hks⟩, hRat, hUniq, hA, hB, hC⟩ :=
    Complex.symmedian_point_complex (e A) (e B) (e C) (complex_area_ne_zero hI)
  dsimp only at hk hRat hUniq hA hB hC
  simp only [hnorm] at hk
  let K := e.symm k
  have heK : e K = k := e.apply_symm_apply k
  have hline (X Y Z : P) := infDist_line_map e X Y Z
  have hsymmetric (X Y Z : P) (hz : ∃ t : ℝ, k - e X = t • (Submodule.reflection
      (ℝ ∙ (NormedSpace.normalize (e Y - e X) + NormedSpace.normalize (e Z - e X))))
      ((e Y - e X) + (e Z - e X))) :
      ∃ t : ℝ, K -ᵥ X = t • (Submodule.reflection
        (ℝ ∙ (NormedSpace.normalize (Y -ᵥ X) + NormedSpace.normalize (Z -ᵥ X))))
        ((Y -ᵥ X) + (Z -ᵥ X)) := by
    obtain ⟨t, ht⟩ := hz
    refine ⟨t, e.linearIsometryEquiv.injective ?_⟩
    rw [e.map_vsub, heK, map_smul, hreflect]
    exact ht
  refine ⟨K, ?_, ⟨r, s, hr, hs, hrs, ?_⟩, ?_, ?_, hsymmetric A B C hA,
    hsymmetric B C A hB, hsymmetric C A B hC⟩
  · exact e.injective (heK.trans (hk.trans (hcoords _ _).symm))
  · exact e.injective (heK.trans (hks.trans (hcoords _ _).symm))
  · rw [← heK] at hRat
    simpa only [hline, hnorm] using hRat
  · rintro X ⟨r', s', hr', hs', hrs', hX⟩ hR
    apply e.injective
    rw [heK]
    exact hUniq (e X) ⟨r', s', hr', hs', hrs', (congrArg e hX).trans (hcoords _ _)⟩
      (by simpa only [hline, hnorm] using hR)

end EuclideanGeometry
