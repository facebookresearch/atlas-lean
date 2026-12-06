/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Pitot's theorem

The sums of the lengths of opposite sides of a quadrilateral with an incircle are equal.
In the plane the converse holds when the diagonals meet strictly between their endpoints.
Contacts lie on the closed sides, not just on their supporting lines.

For the converse, the crossing and the length equality give a consistent inward orientation,
using Mathlib’s area form and right-angle rotation.
The angle bisectors at `b` and `c` determine a common radius and a contact on `bc`. The opposite
side sum then determines the projection on `da`; the inward orientation places this contact
strictly between its endpoints, and places the contacts on `ab` and `cd` on the closed sides.

## References

* K. S. Kedlaya, *Geometry Unbound*, 17 January 2006, Theorem 8.3.1.
* P. Yiu, *Euclidean Geometry*, Florida Atlantic University (2001), Theorem 10.3.1.
-/

public section

open scoped Affine

namespace EuclideanGeometry.Sphere

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- A sphere is an incircle of `abcd` if its radius is positive and it is tangent to each
supporting line at a point weakly between the corresponding endpoints. -/
structure IsQuadrilateralIncircle (s : Sphere P) (a b c d : P) : Prop where
  /-- The incircle has positive radius. -/
  radius_pos : 0 < s.radius
  /-- The first contact lies on the closed side from `a` to `b`. -/
  side_ab : ∃ p, s.IsTangentAt p (line[ℝ, a, b]) ∧ Wbtw ℝ a p b
  /-- The second contact lies on the closed side from `b` to `c`. -/
  side_bc : ∃ p, s.IsTangentAt p (line[ℝ, b, c]) ∧ Wbtw ℝ b p c
  /-- The third contact lies on the closed side from `c` to `d`. -/
  side_cd : ∃ p, s.IsTangentAt p (line[ℝ, c, d]) ∧ Wbtw ℝ c p d
  /-- The fourth contact lies on the closed side from `d` to `a`. -/
  side_da : ∃ p, s.IsTangentAt p (line[ℝ, d, a]) ∧ Wbtw ℝ d p a

/-- **Pitot's theorem.** If a positive-radius sphere is tangent to all four supporting lines
of `abcd`, with each contact on the corresponding closed side, the two sums of opposite side
lengths are equal. This direction does not require a convexity hypothesis. -/
theorem IsQuadrilateralIncircle.opposite_dist_add_eq {s : Sphere P} {a b c d : P}
    (h : s.IsQuadrilateralIncircle a b c d) :
    dist a b + dist c d = dist b c + dist d a := by
  obtain ⟨p, hp, hp'⟩ := h.side_ab
  obtain ⟨q, hq, hq'⟩ := h.side_bc
  obtain ⟨r, hr, hr'⟩ := h.side_cd
  obtain ⟨t, ht, ht'⟩ := h.side_da
  have ha := hp.dist_eq_of_mem_of_mem ht (left_mem_affineSpan_pair ℝ a b)
    (right_mem_affineSpan_pair ℝ d a)
  have hb := hp.dist_eq_of_mem_of_mem hq (right_mem_affineSpan_pair ℝ a b)
    (left_mem_affineSpan_pair ℝ b c)
  have hc := hq.dist_eq_of_mem_of_mem hr (right_mem_affineSpan_pair ℝ b c)
    (left_mem_affineSpan_pair ℝ c d)
  have hd := hr.dist_eq_of_mem_of_mem ht (right_mem_affineSpan_pair ℝ c d)
    (left_mem_affineSpan_pair ℝ d a)
  rw [← hp'.dist_add_dist, ← hq'.dist_add_dist, ← hr'.dist_add_dist, ← ht'.dist_add_dist]
  rw [dist_comm p b, dist_comm q c, dist_comm r d, dist_comm t a, ha, hb, hc, hd]
  ring

end EuclideanGeometry.Sphere

open scoped RealInnerProductSpace EuclideanSpace

namespace EuclideanGeometry.Sphere

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

local notation "PlaneOrientation" => Orientation ℝ Plane (Fin 2)

private theorem norm_sq_components (ρ : PlaneOrientation) (u v : Plane) (hu : ‖u‖ = 1) :
    ‖v‖ ^ 2 = ⟪u, v⟫ ^ 2 + ⟪ρ.rightAngleRotation u, v⟫ ^ 2 := by
  rw [ρ.inner_rightAngleRotation_left]
  simpa only [hu, one_pow, one_mul] using (ρ.inner_sq_add_areaForm_sq u v).symm

private theorem plane_component_sum (ρ : PlaneOrientation) (u v : Plane) (hu : ‖u‖ = 1) :
    ⟪u, v⟫ • u + ⟪ρ.rightAngleRotation u, v⟫ • ρ.rightAngleRotation u = v := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    ρ.inner_rightAngleRotation_left u v, ρ.inner_rightAngleRotation_left u w]
  simpa only [hu, one_pow, one_mul] using ρ.inner_mul_inner_add_areaForm_mul_areaForm u v w

private theorem tangent_contact_of_perpendicular {s : Sphere Plane} {a b p : Plane}
    (hp : p ∈ s) (hseg : Wbtw ℝ a p b) (hn : ⟪b - a, p - s.center⟫ = 0) :
    s.IsTangentAt p (line[ℝ, a, b]) := by
  obtain ⟨t, ht, rfl⟩ := hseg
  have ha : a ∈ line[ℝ, a, b] := left_mem_affineSpan_pair ℝ a b
  have hb : b ∈ line[ℝ, a, b] := right_mem_affineSpan_pair ℝ a b
  refine ⟨hp, AffineMap.lineMap_mem t ha hb, ?_⟩
  intro x hx
  obtain ⟨u, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  rw [mem_orthRadius_iff_inner_left, vsub_eq_sub, vsub_eq_sub]
  have hh : (AffineMap.lineMap a b u - AffineMap.lineMap a b t : Plane) = (u - t) • (b - a) := by
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_add_right_eq_sub,
      sub_smul]
  rw [hh, real_inner_smul_left, hn, mul_zero]

private theorem contact_of_projected_offset {s : Sphere Plane} {a b e : Plane} {length k : ℝ}
    (he : ‖e‖ = 1) (hlen : 0 < length) (hb : b - a = length • e)
    (hk₀ : 0 ≤ k) (hk₁ : k ≤ length) (hr : 0 ≤ s.radius)
    (hproj : ⟪e, s.center - a⟫ = k)
    (hdist : ‖s.center - a‖ ^ 2 = k ^ 2 + s.radius ^ 2) :
    ∃ p, s.IsTangentAt p (line[ℝ, a, b]) ∧ Wbtw ℝ a p b := by
  let p := a + k • e
  refine ⟨p, ?_⟩
  have hseg : Wbtw ℝ a p b := by
    refine ⟨k / length, ⟨div_nonneg hk₀ hlen.le, (div_le_one hlen).2 hk₁⟩, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hb, smul_smul,
      div_mul_cancel₀ _ hlen.ne', add_comm]
  have hdiff : s.center - p = s.center - a - k • e := by dsimp [p]; abel
  have hunit : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hperp : ⟪e, s.center - p⟫ = 0 := by
    rw [hdiff, inner_sub_right, hproj, real_inner_smul_right, hunit, mul_one, sub_self]
  have hsqr : ‖s.center - p‖ ^ 2 = s.radius ^ 2 := by
    rw [hdiff, norm_sub_sq_real, hdist, real_inner_smul_right, real_inner_comm e (s.center - a),
      hproj, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
    ring
  have hp : p ∈ s := by
    rw [mem_sphere, dist_comm, dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) hr).mp hsqr
  refine ⟨tangent_contact_of_perpendicular hp hseg ?_, hseg⟩
  rw [hb, real_inner_smul_left, ← neg_sub, inner_neg_right, hperp, neg_zero, mul_zero]

private theorem positive_offset_of_inward {u n v e : Plane} {k r : ℝ}
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hr : 0 < r)
    (hv : v = k • u + r • n) (hproj : ⟪e, v⟫ = k) (hin : 0 < ⟪n, e⟫) : 0 < k := by
  have hle : ⟪u, e⟫ ≤ 1 := by simpa [hu, he] using real_inner_le_norm u e
  rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm u e, real_inner_comm n e] at hproj
  have h : k * (1 - ⟪u, e⟫) = r * ⟪n, e⟫ := by linarith
  by_contra! hneg
  have hp := mul_nonpos_of_nonpos_of_nonneg hneg (sub_nonneg.mpr hle)
  linarith [mul_pos hr hin]

private theorem fourth_contact {s : Sphere Plane} {a d u v n m e : Plane}
    {x y length : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hlen : 0 < length)
    (hr : 0 < s.radius) (hd : d - a = length • e) (hsum : x + y = length)
    (hl : s.center - a = x • u + s.radius • n)
    (hr' : s.center - d = y • v + s.radius • m)
    (ha : ‖s.center - a‖ ^ 2 = x ^ 2 + s.radius ^ 2)
    (hb : ‖s.center - d‖ ^ 2 = y ^ 2 + s.radius ^ 2)
    (hn : 0 < ⟪n, e⟫) (hm : 0 < ⟪m, -e⟫) :
    0 < x ∧ 0 < y ∧ ∃ p, s.IsTangentAt p (line[ℝ, a, d]) ∧ Wbtw ℝ a p d := by
  have hd' : s.center - d = (s.center - a) - length • e := by rw [← hd]; abel
  have hproj : ⟪e, s.center - a⟫ = x := by
    rw [hd', norm_sub_sq_real, ha, real_inner_smul_right, real_inner_comm e (s.center - a),
      norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs] at hb
    have hy : y = length - x := by linarith
    rw [hy] at hb
    apply mul_left_cancel₀ hlen.ne'
    nlinarith
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hdproj : ⟪-e, s.center - d⟫ = y := by
    rw [inner_neg_left, hd', inner_sub_right, hproj, real_inner_smul_right, hee, mul_one]
    linarith
  have hx := positive_offset_of_inward hu he hr hl hproj hn
  have hy := positive_offset_of_inward hv (by simpa only [norm_neg] using he) hr hr' hdproj hm
  exact ⟨hx, hy, contact_of_projected_offset he hlen hd hx.le (by linarith) hr.le hproj ha⟩

private theorem opposite_ray_of_sbtw {a o c : Plane} (h : Sbtw ℝ a o c) :
    ∃ lam : ℝ, 0 < lam ∧ c - o = (-lam) • (a - o) := by
  obtain ⟨_, t, ht, rfl⟩ := sbtw_iff_left_ne_and_right_mem_image_Ioi.mp h
  refine ⟨t - 1, sub_pos.mpr ht, ?_⟩
  simpa only [vsub_eq_sub, neg_sub] using AffineMap.lineMap_vsub_right a o t

private theorem smul_of_areaForm_eq_zero (ρ : PlaneOrientation) {u v : Plane} (hu : u ≠ 0)
    (h : ρ.areaForm u v = 0) : ∃ k : ℝ, v = k • u := by
  refine ⟨⟪u, v⟫ / ‖u‖ ^ 2, ?_⟩
  apply ext_inner_right ℝ
  intro w
  rw [real_inner_smul_left, div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))]
  have q := ρ.inner_mul_inner_add_areaForm_mul_areaForm u v w
  rw [h, zero_mul, add_zero] at q
  linarith

private theorem abs_sub_lt_add_of_positive {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |u - v| < u + v := by
  rw [abs_lt]
  constructor <;> linarith

private theorem crossed_areaForm_ne_zero_of_pitot (ρ : PlaneOrientation) {u v : Plane}
    {lam μ : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hlam : 0 < lam) (hμ : 0 < μ)
    (heq : ‖u - v‖ + ‖(-lam) • u - (-μ) • v‖ = ‖v - (-lam) • u‖ + ‖(-μ) • v - u‖) :
    ρ.areaForm u v ≠ 0 := by
  intro h
  obtain ⟨k, rfl⟩ := smul_of_areaForm_eq_zero ρ hu h
  have hk : k ≠ 0 := by intro hk; exact hv (by simp [hk])
  have h₁ : (u - k • u : Plane) = (1 - k) • u := by rw [sub_smul, one_smul]
  have h₂ : ((-lam) • u - (-μ) • k • u : Plane) = ((-lam) - (-μ) * k) • u := by
    rw [smul_smul, sub_smul]
  have h₃ : (k • u - (-lam) • u : Plane) = (k - (-lam)) • u := by rw [sub_smul]
  have h₄ : ((-μ) • k • u - u : Plane) = ((-μ) * k - 1) • u := by
    rw [sub_smul, one_smul, smul_smul]
  rw [h₁, h₂, h₃, h₄] at heq
  simp only [norm_smul, Real.norm_eq_abs, ← add_mul] at heq
  have hscalar := mul_right_cancel₀ (norm_ne_zero_iff.mpr hu) heq
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · let l : ℝ := -k
    have hl : 0 < l := neg_pos.mpr hneg
    have hn : 0 < μ * l := mul_pos hμ hl
    have hlk : k = -l := by simp [l]
    rw [hlk] at hscalar
    have hA : 1 - (-l) = 1 + l := by ring
    have hB : -lam - (-μ) * (-l) = -(lam + μ * l) := by ring
    have hC : -l - (-lam) = lam - l := by ring
    have hD : (-μ) * (-l) - 1 = μ * l - 1 := by ring
    rw [hA, hB, hC, hD, abs_of_pos (add_pos zero_lt_one hl), abs_neg,
      abs_of_pos (add_pos hlam hn)] at hscalar
    linarith [abs_sub_lt_add_of_positive hlam hl, abs_sub_lt_add_of_positive hn zero_lt_one]
  · have hn : 0 < μ * k := mul_pos hμ hpos
    have hB : -lam - (-μ) * k = -(lam - μ * k) := by ring
    have hC : k - (-lam) = k + lam := by ring
    have hD : (-μ) * k - 1 = -(μ * k + 1) := by ring
    rw [hB, hC, hD, abs_neg, abs_neg, abs_of_pos (add_pos hpos hlam),
      abs_of_pos (add_pos hn zero_lt_one)] at hscalar
    linarith [abs_sub_lt_add_of_positive zero_lt_one hpos, abs_sub_lt_add_of_positive hlam hn]

private theorem inward_orientation_of_crossing {a b c d o : Plane}
    (hac : Sbtw ℝ a o c) (hbd : Sbtw ℝ b o d)
    (heq : dist a b + dist c d = dist b c + dist d a) :
    ∃ ρ : PlaneOrientation,
      0 < ρ.areaForm (c - b) (a - b) ∧ 0 < ρ.areaForm (c - b) (d - c) ∧
      0 < ρ.areaForm (b - a) (d - a) ∧ 0 < ρ.areaForm (d - c) (a - d) := by
  let u := a - o
  let v := b - o
  obtain ⟨lam, hlam, hc⟩ := opposite_ray_of_sbtw hac
  obtain ⟨μ, hμ, hd⟩ := opposite_ray_of_sbtw hbd
  have hu : u ≠ 0 := sub_ne_zero.mpr hac.ne_left.symm
  have hv : v ≠ 0 := sub_ne_zero.mpr hbd.ne_left.symm
  have hab : a - b = u - v := by dsimp [u, v]; abel
  have hba : b - a = v - u := by dsimp [u, v]; abel
  have hbc : b - c = v - (-lam) • u := by
    calc
      b - c = (b - o) - (c - o) := by abel
      _ = _ := by rw [hc]
  have hcb : c - b = (-lam) • u - v := by
    calc
      c - b = (c - o) - (b - o) := by abel
      _ = _ := by rw [hc]
  have hcd : c - d = (-lam) • u - (-μ) • v := by
    calc
      c - d = (c - o) - (d - o) := by abel
      _ = _ := by rw [hc, hd]
  have hdc : d - c = (-μ) • v - (-lam) • u := by
    calc
      d - c = (d - o) - (c - o) := by abel
      _ = _ := by rw [hc, hd]
  have hda : d - a = (-μ) • v - u := by
    calc
      d - a = (d - o) - (a - o) := by abel
      _ = _ := by rw [hd]
  have had : a - d = u - (-μ) • v := by
    calc
      a - d = (a - o) - (d - o) := by abel
      _ = _ := by rw [hd]
  have heq' : ‖u - v‖ + ‖(-lam) • u - (-μ) • v‖ = ‖v - (-lam) • u‖ + ‖(-μ) • v - u‖ := by
    simpa only [dist_eq_norm, hab, hbc, hcd, hda] using heq
  let std : PlaneOrientation := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  have hn := crossed_areaForm_ne_zero_of_pitot std hu hv hlam hμ heq'
  obtain ⟨ρ, hpos⟩ : ∃ ρ : PlaneOrientation, 0 < ρ.areaForm u v := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨-std, by simpa only [Orientation.areaForm_neg_orientation, LinearMap.neg_apply]
        using neg_pos.mpr h⟩
    · exact ⟨std, h⟩
  have h₁ : ρ.areaForm (c - b) (a - b) = (1 + lam) * ρ.areaForm u v := by
    rw [hcb, hab]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      Orientation.areaForm_apply_self, ρ.areaForm_swap v u]
    ring
  have h₂ : ρ.areaForm (c - b) (d - c) = (lam * (1 + μ)) * ρ.areaForm u v := by
    rw [hcb, hdc]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      Orientation.areaForm_apply_self, ρ.areaForm_swap v u]
    ring
  have h₃ : ρ.areaForm (b - a) (d - a) = (1 + μ) * ρ.areaForm u v := by
    rw [hba, hda]
    simp only [map_sub, map_smul, LinearMap.sub_apply, smul_eq_mul,
      Orientation.areaForm_apply_self, ρ.areaForm_swap v u]
    ring
  have h₄ : ρ.areaForm (d - c) (a - d) = (μ * (1 + lam)) * ρ.areaForm u v := by
    rw [hdc, had]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      Orientation.areaForm_apply_self, ρ.areaForm_swap v u]
    ring
  exact ⟨ρ, by rw [h₁]; positivity, by rw [h₂]; positivity,
    by rw [h₃]; positivity, by rw [h₄]; positivity⟩

private theorem normal_dot_from_positive_areaForm {ρ : PlaneOrientation} {u v : Plane}
    (h : 0 < ρ.areaForm u v) :
    0 < ⟪ρ.rightAngleRotation (NormedSpace.normalize u), NormedSpace.normalize v⟫ := by
  have hu : u ≠ 0 := by rintro rfl; simp at h
  have hv : v ≠ 0 := by rintro rfl; simp at h
  rw [ρ.inner_rightAngleRotation_left]
  simp only [NormedSpace.normalize, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hv))
    (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hu)) h)

private theorem corner_arithmetic {α β r t : ℝ} (hunit : α ^ 2 + β ^ 2 = 1)
    (hα : 0 < 1 - α) (ht : t = r * β / (1 - α)) :
    t * α + r * β = t ∧ t * β - r * α = r := by
  have h := (eq_div_iff hα.ne').mp ht
  refine ⟨by linarith, ?_⟩
  have h' : t * β = r * (1 + α) := by
    apply mul_right_cancel₀ hα.ne'
    calc
      (t * β) * (1 - α) = (t * (1 - α)) * β := by ring
      _ = r * β ^ 2 := by rw [h]; ring
      _ = r * (1 + α) * (1 - α) := by
        rw [show β ^ 2 = (1 + α) * (1 - α) by linarith [calc
          (1 + α) * (1 - α) = 1 - α ^ 2 := by ring
          _ = β ^ 2 := by linarith]]
        ring
  linarith


/-- **Converse of Pitot's theorem.** For a planar quadrilateral whose diagonals meet strictly
between their endpoints, equality of the two sums of opposite side lengths gives a
positive-radius incircle tangent on all four closed sides. -/
theorem exists_quadrilateralIncircle_of_opposite_dist_add_eq {a b c d o : Plane}
    (hac : Sbtw ℝ a o c) (hbd : Sbtw ℝ b o d)
    (heq : dist a b + dist c d = dist b c + dist d a) :
    ∃ s : Sphere Plane, s.IsQuadrilateralIncircle a b c d := by
  obtain ⟨ρ, h₁, h₂, h₃, h₄⟩ := inward_orientation_of_crossing hac hbd heq
  have hw₀ : b - a ≠ 0 := by intro h; rw [h] at h₃; simp at h₃
  have he₀ : c - b ≠ 0 := by intro h; rw [h] at h₁; simp at h₁
  have hg₀ : d - c ≠ 0 := by intro h; rw [h] at h₂; simp at h₂
  have hf₀ : d - a ≠ 0 := by intro h; rw [h] at h₃; simp at h₃
  let w := NormedSpace.normalize (b - a)
  let e := NormedSpace.normalize (c - b)
  let g := NormedSpace.normalize (d - c)
  let f := NormedSpace.normalize (d - a)
  have hw : ‖w‖ = 1 := NormedSpace.norm_normalize hw₀
  have he : ‖e‖ = 1 := NormedSpace.norm_normalize he₀
  have hg : ‖g‖ = 1 := NormedSpace.norm_normalize hg₀
  have hf : ‖f‖ = 1 := NormedSpace.norm_normalize hf₀
  let n := ρ.rightAngleRotation e
  let nAB := ρ.rightAngleRotation w
  let nCD := ρ.rightAngleRotation g
  have unit_BA : NormedSpace.normalize (a - b) = -w := by
    rw [← neg_sub, NormedSpace.normalize_neg]
  have unit_DA : NormedSpace.normalize (a - d) = -f := by
    rw [← neg_sub, NormedSpace.normalize_neg]
  have hB : 0 < ⟪n, -w⟫ := by simpa only [n, e, unit_BA] using normal_dot_from_positive_areaForm h₁
  have hC : 0 < ⟪n, g⟫ := normal_dot_from_positive_areaForm h₂
  have hA : 0 < ⟪nAB, f⟫ := normal_dot_from_positive_areaForm h₃
  have hD : 0 < ⟪nCD, -f⟫ := by
    simpa only [nCD, g, unit_DA] using normal_dot_from_positive_areaForm h₄
  let α := ⟪e, -w⟫
  let β := ⟪n, -w⟫
  let γ := ⟪-e, g⟫
  let δ := ⟪n, g⟫
  have hαβ : α ^ 2 + β ^ 2 = 1 := by
    have h := norm_sq_components ρ e (-w) he
    simpa only [norm_neg, hw, one_pow] using h.symm
  have hγδ : γ ^ 2 + δ ^ 2 = 1 := by
    have h := norm_sq_components ρ e g he
    simpa only [hg, one_pow, γ, inner_neg_left, neg_sq] using h.symm
  have hα : 0 < 1 - α := by
    nlinarith [hαβ, mul_pos hB hB, sq_nonneg (α - 1)]
  have hγ : 0 < 1 - γ := by
    nlinarith [hγδ, mul_pos hC hC, sq_nonneg (γ - 1)]
  let ab := ‖b - a‖
  let bc := ‖c - b‖
  let cd := ‖d - c‖
  let ad := ‖d - a‖
  have hab₀ : 0 < ab := norm_pos_iff.mpr hw₀
  have hbc₀ : 0 < bc := norm_pos_iff.mpr he₀
  have hcd₀ : 0 < cd := norm_pos_iff.mpr hg₀
  have had₀ : 0 < ad := norm_pos_iff.mpr hf₀
  have hab : b - a = ab • w := (NormedSpace.norm_smul_normalize _).symm
  have hbc : c - b = bc • e := (NormedSpace.norm_smul_normalize _).symm
  have hcd : d - c = cd • g := (NormedSpace.norm_smul_normalize _).symm
  have had : d - a = ad • f := (NormedSpace.norm_smul_normalize _).symm
  have hlength : ab + cd = bc + ad := by
    simpa only [dist_comm a b, dist_comm c d, dist_comm b c, dist_eq_norm] using heq
  let cotB := β / (1 - α)
  let cotC := δ / (1 - γ)
  have hCotB : 0 < cotB := div_pos hB hα
  have hCotC : 0 < cotC := div_pos hC hγ
  let r := bc / (cotB + cotC)
  have hr : 0 < r := div_pos hbc₀ (add_pos hCotB hCotC)
  let x := r * cotB
  let y := r * cotC
  have hx₀ : 0 < x := mul_pos hr hCotB
  have hy₀ : 0 < y := mul_pos hr hCotC
  have hxy : x + y = bc := by
    dsimp only [x, y, r]
    rw [← mul_add, div_mul_cancel₀ _ (add_pos hCotB hCotC).ne']
  obtain ⟨hB₁, hB₂⟩ := corner_arithmetic hαβ hα (show x = r * β / (1 - α) by
    dsimp only [x, cotB]; rw [mul_div_assoc])
  obtain ⟨hC₁, hC₂⟩ := corner_arithmetic hγδ hγ (show y = r * δ / (1 - γ) by
    dsimp only [y, cotC]; rw [mul_div_assoc])
  let s : Sphere Plane := ⟨b + x • e + r • n, r⟩
  have ctrB : s.center - b = x • e + r • n := by dsimp [s]; abel
  have ctrC : s.center - c = y • (-e) + r • n := by
    calc
      s.center - c = (s.center - b) - (c - b) := by abel
      _ = (x - bc) • e + r • n := by rw [ctrB, hbc, sub_smul]; abel
      _ = _ := by rw [show x - bc = -y by linarith, neg_smul, smul_neg]
  have nAB_e : ⟪nAB, e⟫ = β := by
    change ⟪ρ.rightAngleRotation w, e⟫ = ⟪ρ.rightAngleRotation e, -w⟫
    rw [inner_neg_right, ρ.inner_rightAngleRotation_left w e,
      ρ.inner_rightAngleRotation_left e w, ρ.areaForm_swap w e]
  have nAB_n : ⟪nAB, n⟫ = -α := by
    rw [ρ.inner_comp_rightAngleRotation, real_inner_comm e w]
    simp only [α, inner_neg_right, neg_neg]
  have nCD_e : ⟪nCD, -e⟫ = δ := by
    change ⟪ρ.rightAngleRotation g, -e⟫ = ⟪ρ.rightAngleRotation e, g⟫
    rw [inner_neg_right, ρ.inner_rightAngleRotation_left g e,
      ρ.inner_rightAngleRotation_left e g, ρ.areaForm_swap g e, neg_neg]
  have nCD_n : ⟪nCD, n⟫ = -γ := by
    rw [ρ.inner_comp_rightAngleRotation, real_inner_comm e g]
    simp only [γ, inner_neg_left, neg_neg]
  have dotBw : ⟪w, s.center - b⟫ = -x := by
    have h : ⟪-w, s.center - b⟫ = x := by
      rw [ctrB, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm e (-w), real_inner_comm n (-w)]
      exact hB₁
    rwa [inner_neg_left, neg_eq_iff_eq_neg] at h
  have dotBn : ⟪nAB, s.center - b⟫ = r := by
    rw [ctrB, inner_add_right, real_inner_smul_right, real_inner_smul_right, nAB_e, nAB_n]
    linarith
  have dotCg : ⟪g, s.center - c⟫ = y := by
    rw [ctrC, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (-e) g, real_inner_comm n g]
    exact hC₁
  have dotCn : ⟪nCD, s.center - c⟫ = r := by
    rw [ctrC, inner_add_right, real_inner_smul_right, real_inner_smul_right, nCD_e, nCD_n]
    linarith
  have ww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have gg : ⟪g, g⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hg, one_pow]
  have nw : ⟪nAB, w⟫ = 0 := ρ.inner_rightAngleRotation_self w
  have ng : ⟪nCD, g⟫ = 0 := ρ.inner_rightAngleRotation_self g
  have ctrA : s.center - a = (s.center - b) + ab • w := by rw [← hab]; abel
  have ctrD : s.center - d = (s.center - c) - cd • g := by rw [← hcd]; abel
  let u := ab - x
  let v := cd - y
  have huv : u + v = ad := by dsimp [u, v]; linarith
  have dotAw : ⟪w, s.center - a⟫ = u := by
    rw [ctrA, inner_add_right, real_inner_smul_right, ww, mul_one, dotBw]; dsimp [u]; ring
  have dotAn : ⟪nAB, s.center - a⟫ = r := by
    rw [ctrA, inner_add_right, real_inner_smul_right, nw, mul_zero, add_zero, dotBn]
  have dotDg : ⟪g, s.center - d⟫ = -v := by
    rw [ctrD, inner_sub_right, real_inner_smul_right, gg, mul_one, dotCg]; dsimp [v]; ring
  have dotDn : ⟪nCD, s.center - d⟫ = r := by
    rw [ctrD, inner_sub_right, real_inner_smul_right, ng, mul_zero, sub_zero, dotCn]
  have hAframe : s.center - a = u • w + r • nAB := by
    rw [← plane_component_sum ρ w (s.center - a) hw, dotAw, dotAn]
  have hDframe : s.center - d = v • (-g) + r • nCD := by
    rw [← plane_component_sum ρ g (s.center - d) hg, dotDg, dotDn, neg_smul, smul_neg]
  have hAsq : ‖s.center - a‖ ^ 2 = u ^ 2 + r ^ 2 := by
    rw [norm_sq_components ρ w _ hw, dotAw, dotAn]
  have hDsq : ‖s.center - d‖ ^ 2 = v ^ 2 + r ^ 2 := by
    rw [norm_sq_components ρ g _ hg, dotDg, dotDn, neg_sq]
  obtain ⟨hu, hv, p, hp, hp'⟩ := fourth_contact hw (by simpa only [norm_neg] using hg) hf
    had₀ hr had huv hAframe hDframe hAsq hDsq hA hD
  have ee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have nn : ⟪n, n⟫ = 1 := by rw [ρ.inner_comp_rightAngleRotation, ee]
  have ne : ⟪n, e⟫ = 0 := ρ.inner_rightAngleRotation_self e
  have dotBe : ⟪e, s.center - b⟫ = x := by
    rw [ctrB, inner_add_right, real_inner_smul_right, real_inner_smul_right, ee,
      real_inner_comm n e, ne, mul_one, mul_zero, add_zero]
  have dotBn' : ⟪n, s.center - b⟫ = r := by
    rw [ctrB, inner_add_right, real_inner_smul_right, real_inner_smul_right, ne, nn,
      mul_zero, mul_one, zero_add]
  have hbSq : ‖s.center - b‖ ^ 2 = x ^ 2 + r ^ 2 := by
    rw [norm_sq_components ρ e _ he, dotBe, dotBn']
  have hcSq : ‖s.center - c‖ ^ 2 = y ^ 2 + r ^ 2 := by
    rw [norm_sq_components ρ g _ hg, dotCg, dotCn]
  refine ⟨s, ⟨hr, ?_, ?_, ?_, ?_⟩⟩
  · exact contact_of_projected_offset hw hab₀ hab hu.le (by dsimp [u]; linarith [hx₀])
      hr.le dotAw hAsq
  · exact contact_of_projected_offset he hbc₀ hbc hx₀.le (by linarith [hy₀]) hr.le dotBe hbSq
  · exact contact_of_projected_offset hg hcd₀ hcd hy₀.le (by dsimp [v] at hv; linarith)
      hr.le dotCg hcSq
  · have hline : (line[ℝ, a, d] : AffineSubspace ℝ Plane) = line[ℝ, d, a] :=
      AffineSubspace.affineSpan_pair_comm
    exact ⟨p, hline ▸ hp, wbtw_comm.mp hp'⟩

/-- **Pitot's theorem and converse.** For four points in the Euclidean plane whose diagonals
meet strictly between their endpoints, a positive-radius circle tangent on all four closed
sides exists exactly when the two sums of opposite side lengths are equal. -/
theorem exists_quadrilateralIncircle_iff_opposite_dist_add_eq {a b c d o : Plane}
    (hac : Sbtw ℝ a o c) (hbd : Sbtw ℝ b o d) :
    (∃ s : Sphere Plane, s.IsQuadrilateralIncircle a b c d) ↔
      dist a b + dist c d = dist b c + dist d a :=
  ⟨fun ⟨_, h⟩ ↦ h.opposite_dist_add_eq,
    exists_quadrilateralIncircle_of_opposite_dist_add_eq hac hbd⟩

end EuclideanGeometry.Sphere
