/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Geometry.Euclidean.Sphere.Tangent
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Centers of similitude of two circles

We characterize the nonidentity homotheties that carry one positive-radius sphere onto
another in a nontrivial real Euclidean affine space. A positive ratio gives the external
center of similitude (when the radii differ), and a negative ratio gives the internal
center. In the plane, a common tangent line to circles of different positive radii
contains one of these centers.

## Reference

* R. A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle
  and the Circle*, Houghton Mifflin (1929), §25, pp. 18–19.
-/

public section

open AffineMap
open scoped RealInnerProductSpace

namespace EuclideanGeometry.Sphere

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace P] [NormedAddTorsor E P]

/-- The external center of similitude divides the center line with affine parameter
`(1 - t.radius / s.radius)⁻¹`. It is the center for the positive ratio when the radii
are positive and distinct. -/
noncomputable def externalSimilitudeCenter (s t : Sphere P) : P :=
  lineMap s.center t.center (1 - t.radius / s.radius)⁻¹

/-- The internal center of similitude divides the center line with affine parameter
`(1 + t.radius / s.radius)⁻¹`. It is the center for the negative ratio when both radii
are positive. -/
noncomputable def internalSimilitudeCenter (s t : Sphere P) : P :=
  lineMap s.center t.center (1 + t.radius / s.radius)⁻¹

/-- The external center of similitude of `s` and `t` is the point from `s.center` toward
`t.center` with affine parameter `(1 - t.radius / s.radius)⁻¹`. -/
theorem externalSimilitudeCenter_eq_lineMap (s t : Sphere P) :
    externalSimilitudeCenter s t = lineMap s.center t.center (1 - t.radius / s.radius)⁻¹ := by
  rw [externalSimilitudeCenter]

/-- The internal center of similitude of `s` and `t` is the point from `s.center` toward
`t.center` with affine parameter `(1 + t.radius / s.radius)⁻¹`. -/
theorem internalSimilitudeCenter_eq_lineMap (s t : Sphere P) :
    internalSimilitudeCenter s t = lineMap s.center t.center (1 + t.radius / s.radius)⁻¹ := by
  rw [internalSimilitudeCenter]

private theorem norm_vadd_vsub_base (a : P) (u : E) (hu : ‖u‖ = 1) (k : ℝ) :
    dist (k • u +ᵥ a) a = |k| := by
  rw [dist_vadd_left, norm_smul, Real.norm_eq_abs, hu, mul_one]

private theorem sphere_parameters_of_eq [Nontrivial E] {a b : P} {r s : ℝ} (hr : 0 < r)
    (h : Metric.sphere a r = Metric.sphere b s) : a = b ∧ r = s := by
  have hab : a = b := by
    by_contra hne
    let v : E := b -ᵥ a
    have hv : v ≠ 0 := fun hzero ↦ hne (vsub_eq_zero_iff_eq.mp hzero).symm
    let u : E := NormedSpace.normalize v
    have hu : ‖u‖ = 1 := NormedSpace.norm_normalize hv
    have hnorm : ‖v‖ • u = v := NormedSpace.norm_smul_normalize v
    have hrev : (a -ᵥ b : E) = -(‖v‖ • u) := by
      rw [hnorm]
      exact (neg_vsub_eq_vsub_rev b a).symm
    have hd (k : ℝ) : dist (k • u +ᵥ a) b = |k - ‖v‖| := by
      rw [dist_eq_norm_vsub E, vadd_vsub_assoc, hrev, ← sub_eq_add_neg (k • u), ← sub_smul,
        norm_smul, Real.norm_eq_abs, hu, mul_one]
    have hp : r • u +ᵥ a ∈ Metric.sphere a r := by
      rw [Metric.mem_sphere, norm_vadd_vsub_base a u hu, abs_of_pos hr]
    have hm : (-r) • u +ᵥ a ∈ Metric.sphere a r := by
      rw [Metric.mem_sphere, norm_vadd_vsub_base a u hu, abs_neg, abs_of_pos hr]
    rw [h, Metric.mem_sphere, hd] at hp hm
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) (hp.trans hm.symm)
    rw [sq_abs, sq_abs] at hsq
    nlinarith [mul_pos hr (norm_pos_iff.mpr hv)]
  subst b
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let u : E := NormedSpace.normalize v
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize hv
  have hmem : r • u +ᵥ a ∈ Metric.sphere a r := by
    rw [Metric.mem_sphere, norm_vadd_vsub_base a u hu, abs_of_pos hr]
  rw [h, Metric.mem_sphere, norm_vadd_vsub_base a u hu, abs_of_pos hr] at hmem
  exact ⟨rfl, hmem⟩

private theorem homothety_center_iff {a b z : P} {k : ℝ} (hk : k ≠ 1) :
    homothety z k a = b ↔ z = lineMap a b (1 - k)⁻¹ := by
  have hn : 1 - k ≠ 0 := sub_ne_zero.mpr hk.symm
  constructor
  · intro h
    have hsub : b -ᵥ a = (1 - k) • (z -ᵥ a : E) := by
      rw [← h, homothety_eq_lineMap, lineMap_vsub_right]
    rw [lineMap_apply, hsub, smul_smul, inv_mul_cancel₀ hn, one_smul, vsub_vadd]
  · intro h
    have hsub : homothety z k a -ᵥ a = b -ᵥ a := by
      rw [homothety_eq_lineMap, lineMap_vsub_right, h, lineMap_vsub_left, smul_smul,
        mul_inv_cancel₀ hn, one_smul]
    simpa only [vsub_vadd] using congrArg (fun x : E ↦ x +ᵥ a) hsub

private theorem abs_mul_radius_iff {r₁ r₂ k : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    |k| * r₁ = r₂ ↔ k = r₂ / r₁ ∨ k = -(r₂ / r₁) := by
  rw [← eq_div_iff h₁.ne', ← abs_of_pos (div_pos h₂ h₁), abs_eq_abs]
  simp only [abs_of_pos (div_pos h₂ h₁)]

/-- In a nontrivial real Euclidean affine space, a homothety of nonzero ratio different from one
maps one positive-radius sphere onto another exactly in one of two ways: the positive ratio about
the external center, or its negative about the internal center. For equal radii the positive
ratio is excluded by `k ≠ 1`. -/
theorem homothety_image_eq_iff_similitude [Nontrivial E] {s t : Sphere P} {z : P} {k : ℝ}
    (hs : 0 < s.radius) (ht : 0 < t.radius) (hk₀ : k ≠ 0) (hk₁ : k ≠ 1) :
    homothety z k '' (s : Set P) = (t : Set P) ↔
      (z = externalSimilitudeCenter s t ∧ k = t.radius / s.radius) ∨
      (z = internalSimilitudeCenter s t ∧ k = -(t.radius / s.radius)) := by
  rw [Metric.image_homothety_sphere s.center z s.radius hk₀, Real.norm_eq_abs]
  have hpos : 0 < |k| * s.radius := mul_pos (abs_pos.mpr hk₀) hs
  constructor
  · intro h
    obtain ⟨hc, hr⟩ := sphere_parameters_of_eq hpos h
    have hz := (homothety_center_iff hk₁).1 hc
    rcases (abs_mul_radius_iff hs ht).1 hr with hk | hk
    · exact Or.inl ⟨by simpa only [externalSimilitudeCenter, hk] using hz, hk⟩
    · exact Or.inr ⟨by simpa only [internalSimilitudeCenter, hk, sub_neg_eq_add] using hz, hk⟩
  · intro h
    have hc : homothety z k s.center = t.center := (homothety_center_iff hk₁).2 (by
      rcases h with ⟨hz, hk⟩ | ⟨hz, hk⟩
      · simpa only [externalSimilitudeCenter, hk] using hz
      · simpa only [internalSimilitudeCenter, hk, sub_neg_eq_add] using hz)
    have hr := (abs_mul_radius_iff hs ht).2 (h.imp And.right And.right)
    rw [hc, hr]

/-- For equal nonzero radii, the internal center of similitude is the midpoint of the centers. -/
theorem internalSimilitudeCenter_eq_midpoint {s t : Sphere P} (hs : s.radius ≠ 0)
    (h : t.radius = s.radius) : internalSimilitudeCenter s t = midpoint ℝ s.center t.center := by
  rw [internalSimilitudeCenter, h, div_self hs, midpoint, invOf_eq_inv]
  norm_num

private theorem radius_vector_mem_normal {s : Sphere P} {p : P} {L : AffineSubspace ℝ P}
    (h : s.IsTangentAt p L) : (p -ᵥ s.center : E) ∈ L.directionᗮ := by
  rw [Submodule.mem_orthogonal]
  intro w hw
  have hh := h.inner_left_eq_zero_of_mem (L.vadd_mem_of_mem_direction hw h.mem_space)
  simpa only [vadd_vsub] using hh

/-- A common tangent line to two positive-radius circles of different radii passes through
one of their centers of similitude. The plane and line hypotheses are on the dimensions of
the ambient vector space and of the line's direction. -/
theorem external_or_internalSimilitudeCenter_mem_of_isTangent [FiniteDimensional ℝ E]
    {s t : Sphere P} {L : AffineSubspace ℝ P} (hE : Module.finrank ℝ E = 2)
    (hL : Module.finrank ℝ L.direction = 1) (hs : 0 < s.radius) (ht : 0 < t.radius)
    (hr : s.radius ≠ t.radius) (hsL : s.IsTangent L) (htL : t.IsTangent L) :
    externalSimilitudeCenter s t ∈ L ∨ internalSimilitudeCenter s t ∈ L := by
  obtain ⟨p, hp⟩ := hsL
  obtain ⟨q, hq⟩ := htL
  have hpN := radius_vector_mem_normal hp
  have hqN := radius_vector_mem_normal hq
  have hpr : ‖(p -ᵥ s.center : E)‖ = s.radius := by
    rw [← dist_eq_norm_vsub E]; exact mem_sphere.mp hp.mem_sphere
  have hqr : ‖(q -ᵥ t.center : E)‖ = t.radius := by
    rw [← dist_eq_norm_vsub E]; exact mem_sphere.mp hq.mem_sphere
  have hp₀ : (p -ᵥ s.center : E) ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hpr
    exact hs.ne' hpr.symm
  have horth : Module.finrank ℝ L.directionᗮ = 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal L.direction
    omega
  have hspan : (ℝ ∙ (p -ᵥ s.center : E)) = L.directionᗮ :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 hpN) (by
      rw [horth, finrank_span_singleton hp₀])
  rw [← hspan] at hqN
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hqN
  have habs : |k| * s.radius = t.radius := by
    rw [← hpr, ← hqr, ← hk, norm_smul, Real.norm_eq_abs]
  have hk₁ : k ≠ 1 := by
    rintro rfl
    simp only [abs_one, one_mul] at habs
    exact hr habs
  let x : ℝ := (1 - k)⁻¹
  have hx : (1 - x) + x * k = 0 := by
    dsimp only [x]
    field_simp [sub_ne_zero.mpr hk₁.symm]
    ring
  have heq : lineMap p q x = lineMap s.center t.center x := by
    apply vsub_eq_zero_iff_eq.mp
    rw [lineMap_vsub_lineMap, ← hk, lineMap_apply_module, smul_smul, ← add_smul, hx, zero_smul]
  have hm : lineMap s.center t.center (1 - k)⁻¹ ∈ L :=
    heq ▸ lineMap_mem x hp.mem_space hq.mem_space
  rcases (abs_mul_radius_iff hs ht).1 habs with hkpos | hkneg
  · exact Or.inl (by simpa only [externalSimilitudeCenter, hkpos] using hm)
  · exact Or.inr (by simpa only [internalSimilitudeCenter, hkneg, sub_neg_eq_add] using hm)

end EuclideanGeometry.Sphere
