/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.Euclidean.PitotTheorem
import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.LinearCombination

/-!
# Fuss's theorem for bicentric quadrilaterals

The proof uses tangent lengths at the vertices and resolves the circumcenter in the
orthogonal frame of one side and its radius of contact.

## References

* R. A. Johnson, *Modern Geometry* (1929), §125, pp. 95–96.
-/

public section

open AffineSubspace EuclideanGeometry Module
open scoped Affine EuclideanGeometry RealInnerProductSpace

namespace EuclideanGeometry.Sphere

private theorem fuss_algebra {a b c r x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hac : a * c = r ^ 2) (hx : 2 * x = b - a)
    (hy : 4 * b * r * y = (b + c) * (b ^ 2 + r ^ 2) + (a + b) * (r ^ 2 - b ^ 2)) :
    let R₂ := (x + a) ^ 2 + y ^ 2
    let d₂ := x ^ 2 + (y - r) ^ 2
    d₂ < R₂ ∧ (R₂ - d₂) ^ 2 = 2 * r ^ 2 * (R₂ + d₂) := by
  let K := a * b + 2 * r * y - r ^ 2
  have hc : c = r ^ 2 / a := (eq_div_iff ha.ne').mpr ((mul_comm c a).trans hac)
  have hK : 2 * a * b * K = (a ^ 2 + r ^ 2) * (b ^ 2 + r ^ 2) := by
    dsimp only [K]
    linear_combination a * hy + (b ^ 2 + r ^ 2) * hac
  have hpos : 0 < K := by
    have hp : 0 < 2 * a * b * K := by rw [hK]; positivity
    have hab : 0 ≤ 2 * a * b := by positivity
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hab hn)) hp
  dsimp only
  have hd : (x + a) ^ 2 + y ^ 2 - (x ^ 2 + (y - r) ^ 2) = K := by
    dsimp only [K]
    linear_combination a * hx
  refine ⟨sub_pos.mp (by simpa only [hd] using hpos), ?_⟩
  rw [hd]
  have hx' : x = (b - a) / 2 := by linarith
  have hy' : y = ((b + r ^ 2 / a) * (b ^ 2 + r ^ 2) +
      (a + b) * (r ^ 2 - b ^ 2)) / (4 * b * r) := by
    rw [eq_div_iff (by positivity : 4 * b * r ≠ 0), mul_comm y, ← hc]
    exact hy
  dsimp only [K]
  rw [hx', hy']
  field_simp [ha.ne', hb.ne', hr.ne']; ring


variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

variable [Fact (Module.finrank ℝ V = 2)]

private theorem unit_sum_of_inner_eq (ρ : Orientation ℝ V (Fin 2))
    {p u v : V} {t : ℝ} (hp : p ≠ 0) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : u ≠ v) (hpu : ⟪p, u⟫ = t) (hpv : ⟪p, v⟫ = t) :
    u + v = (2 * t / ‖p‖ ^ 2) • p := by
  have hpn : ‖p‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hp)
  have harea : ρ.areaForm p u ^ 2 = ρ.areaForm p v ^ 2 := by
    have h₁ := ρ.inner_sq_add_areaForm_sq p u
    have h₂ := ρ.inner_sq_add_areaForm_sq p v
    rw [hpu, hu, one_pow, mul_one] at h₁
    rw [hpv, hv, one_pow, mul_one] at h₂
    linarith
  have hneg : ρ.areaForm p u + ρ.areaForm p v = 0 := by
    have hp' : (ρ.areaForm p u - ρ.areaForm p v) * (ρ.areaForm p u + ρ.areaForm p v) = 0 := by
      calc
        _ = ρ.areaForm p u ^ 2 - ρ.areaForm p v ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr harea
    rcases mul_eq_zero.mp hp' with he | he
    · have he := sub_eq_zero.mp he
      exfalso
      apply huv
      apply ext_inner_right ℝ
      intro z
      have h₁ := ρ.inner_mul_inner_add_areaForm_mul_areaForm p u z
      have h₂ := ρ.inner_mul_inner_add_areaForm_mul_areaForm p v z
      rw [hpu, he] at h₁
      rw [hpv] at h₂
      exact mul_left_cancel₀ hpn (h₁.symm.trans h₂)
    · exact he
  apply ext_inner_right ℝ
  intro z
  rw [inner_add_left, real_inner_smul_left, div_mul_eq_mul_div, eq_div_iff hpn]
  have h₁ := ρ.inner_mul_inner_add_areaForm_mul_areaForm p u z
  have h₂ := ρ.inner_mul_inner_add_areaForm_mul_areaForm p v z
  rw [hpu] at h₁
  rw [hpv] at h₂
  linear_combination -h₁ - h₂ + ρ.areaForm p z * hneg

private theorem inner_unit_pair_of_equal_contact (ρ : Orientation ℝ V (Fin 2))
    {p u v : V} {r t : ℝ} (hr : 0 < r) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : u ≠ v) (hpu : ⟪p, u⟫ = t) (hpv : ⟪p, v⟫ = t)
    (hp : ‖p‖ ^ 2 = r ^ 2 + t ^ 2) :
    ⟪u, v⟫ = (t ^ 2 - r ^ 2) / (r ^ 2 + t ^ 2) := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0)] at hp
    nlinarith [sq_pos_of_pos hr, sq_nonneg t]
  have h := congrArg (fun w : V ↦ ⟪u, w⟫) (unit_sum_of_inner_eq ρ hp0 hu hv huv hpu hpv)
  change ⟪u, u + v⟫ = ⟪u, (2 * t / ‖p‖ ^ 2) • p⟫ at h
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
    real_inner_comm p u, hpu, hp] at h
  have hden : 0 < r ^ 2 + t ^ 2 := by positivity
  apply (eq_div_iff hden.ne').mpr
  have e := (eq_div_iff hden.ne').mp (show 1 ^ 2 + ⟪u, v⟫ =
    (2 * t * t) / (r ^ 2 + t ^ 2) by rw [← div_mul_eq_mul_div]; exact h)
  linear_combination e

omit [Fact (Module.finrank ℝ V = 2)] in
private theorem vsub_eq_dist_smul_unit_of_wbtw {a b t : P} (ht : Wbtw ℝ a t b) :
    (t -ᵥ a : V) = dist a t • NormedSpace.normalize (b -ᵥ a : V) := by
  rcases ht with ⟨z, hz, rfl⟩
  rw [AffineMap.lineMap_apply, vadd_vsub, dist_comm a,
    dist_eq_norm_vsub V, vadd_vsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hz.1,
    mul_smul, NormedSpace.norm_smul_normalize]

omit [Fact (Module.finrank ℝ V = 2)] in
private theorem inner_unit_ray_eq_dist_of_tangent {s : Sphere P} {a b t : P}
    (h : s.IsTangentAt t line[ℝ, a, b]) (ht : Wbtw ℝ a t b) (hab : b ≠ a) :
    ⟪s.center -ᵥ a, NormedSpace.normalize (b -ᵥ a : V)⟫ = dist a t := by
  let u : V := NormedSpace.normalize (b -ᵥ a : V)
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize (vsub_ne_zero.mpr hab)
  have ha := h.inner_right_eq_zero_of_mem (left_mem_affineSpan_pair ℝ a b)
  have hb := h.inner_right_eq_zero_of_mem (right_mem_affineSpan_pair ℝ a b)
  have horth : ⟪(t -ᵥ s.center : V), (b -ᵥ a : V)⟫ = 0 := by
    rw [← vsub_sub_vsub_cancel_right b a t, inner_sub_right, ha, hb, sub_self]
  have horth' : ⟪(s.center -ᵥ t : V), u⟫ = 0 := by
    have hn : (s.center -ᵥ t : V) = -(t -ᵥ s.center : V) :=
      (neg_vsub_eq_vsub_rev t s.center).symm
    change ⟪(s.center -ᵥ t : V), ‖(b -ᵥ a : V)‖⁻¹ • (b -ᵥ a : V)⟫ = 0
    rw [hn, inner_neg_left, real_inner_smul_right, horth, mul_zero, neg_zero]
  change ⟪(s.center -ᵥ a : V), u⟫ = _
  rw [← vsub_add_vsub_cancel s.center t a, inner_add_left, horth', zero_add,
    vsub_eq_dist_smul_unit_of_wbtw ht]
  change ⟪dist a t • u, u⟫ = _
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]

omit [Fact (Module.finrank ℝ V = 2)] in
private theorem unit_rays_ne {a b d : P} (h : ¬ Collinear ℝ ({a, b, d} : Set P))
    : NormedSpace.normalize (b -ᵥ a : V) ≠ NormedSpace.normalize (d -ᵥ a : V) := by
  intro he
  have hr : (d -ᵥ a : V) = (‖(d -ᵥ a : V)‖ / ‖(b -ᵥ a : V)‖) • (b -ᵥ a : V) := by
    rw [div_eq_mul_inv, mul_smul]
    change (d -ᵥ a : V) = ‖(d -ᵥ a : V)‖ • NormedSpace.normalize (b -ᵥ a : V)
    rw [he, NormedSpace.norm_smul_normalize]
  have hmem : d ∈ line[ℝ, a, b] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨‖(d -ᵥ a : V)‖ / ‖(b -ᵥ a : V)‖, ?_⟩
    rw [AffineMap.lineMap_apply, ← hr, vsub_vadd]
  exact h (collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ a b)
    (right_mem_affineSpan_pair ℝ a b) hmem)

private theorem cos_vertex_angle_of_tangent_contacts (ρ : Orientation ℝ V (Fin 2))
    {s : Sphere P} {a b d t q : P} (hs : 0 < s.radius) (hb : b ≠ a) (hd : d ≠ a)
    (hn : ¬ Collinear ℝ ({a, b, d} : Set P))
    (ht : s.IsTangentAt t line[ℝ, a, b]) (hq : s.IsTangentAt q line[ℝ, a, d])
    (htb : Wbtw ℝ a t b) (hqd : Wbtw ℝ a q d) :
    Real.cos (∠ b a d) = (dist a t ^ 2 - s.radius ^ 2) / (s.radius ^ 2 + dist a t ^ 2) := by
  have he := ht.dist_eq_of_mem_of_mem hq (left_mem_affineSpan_pair ℝ a b)
    (left_mem_affineSpan_pair ℝ a d)
  let u : V := NormedSpace.normalize (b -ᵥ a : V)
  let v : V := NormedSpace.normalize (d -ᵥ a : V)
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize (vsub_ne_zero.mpr hb)
  have hv : ‖v‖ = 1 := NormedSpace.norm_normalize (vsub_ne_zero.mpr hd)
  have hpu := inner_unit_ray_eq_dist_of_tangent ht htb hb
  have hpv := inner_unit_ray_eq_dist_of_tangent hq hqd hd
  rw [← he] at hpv
  have hp := ht.dist_sq_eq_of_mem (left_mem_affineSpan_pair ℝ a b)
  rw [dist_comm a s.center, dist_eq_norm_vsub V] at hp
  have hi := inner_unit_pair_of_equal_contact ρ hs hu hv (unit_rays_ne hn) hpu hpv hp
  have hdv : 0 < ‖(d -ᵥ a : V)‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (vsub_ne_zero.mpr hd))
  have hbu : 0 < ‖(b -ᵥ a : V)‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (vsub_ne_zero.mpr hb))
  have ha : InnerProductGeometry.angle u v = ∠ b a d := by
    change InnerProductGeometry.angle (‖(b -ᵥ a : V)‖⁻¹ • (b -ᵥ a : V))
      (‖(d -ᵥ a : V)‖⁻¹ • (d -ᵥ a : V)) = _
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hbu,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hdv, EuclideanGeometry.angle]
  rw [← ha, ← InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hu hv]
  exact hi

private theorem cos_opposite_angles_sum_zero
    [Oriented ℝ V (Fin 2)] {a b c d : P} (s : Sphere P)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hba : b ≠ a) (hda : d ≠ a) (hbc : b ≠ c) (hdc : d ≠ c) (hbd : b ≠ d)
    {p : P} (hac : Sbtw ℝ a p c) (hbd' : Sbtw ℝ b p d) :
    Real.cos (∠ b a d) + Real.cos (∠ b c d) = 0 := by
  have hall : Cospherical ({b, c, a, d} : Set P) :=
    cospherical_iff_exists_sphere.mpr ⟨s, by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hb
      · exact hc
      · exact ha
      · exact hd⟩
  have hnc : ¬ Collinear ℝ ({b, a, d} : Set P) := by
    apply affineIndependent_iff_not_collinear_set.mp
    apply Cospherical.affineIndependent_of_ne _ hba hbd hda.symm
    exact cospherical_iff_exists_sphere.mpr ⟨s, by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hb
      · exact ha
      · exact hd⟩
  have han : a ∉ line[ℝ, b, d] := by
    intro hh
    exact hnc (collinear_triple_of_mem_affineSpan_pair
      (left_mem_affineSpan_pair ℝ b d) hh (right_mem_affineSpan_pair ℝ b d))
  have hmem : p ∈ line[ℝ, b, d] := by
    obtain ⟨t, _, rfl⟩ := hbd'.wbtw
    exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t, rfl⟩
  have hsign := (hac.sOppSide_of_notMem_of_mem han hmem).oangle_sign_eq_neg
    (left_mem_affineSpan_pair ℝ b d) (right_mem_affineSpan_pair ℝ b d)
  have hn : (∡ b a d).sign ≠ 0 := by
    intro he
    exact hnc (oangle_eq_zero_or_eq_pi_iff_collinear.mp (Real.Angle.sign_eq_zero_iff.mp he))
  have hsum := Real.Angle.eq_add_pi_of_two_zsmul_eq_of_sign_eq_neg (∡ b c d) (∡ b a d)
    (hall.two_zsmul_oangle_eq hbc.symm hdc.symm hba.symm hda.symm) hsign hn
  rw [← cos_oangle_eq_cos_angle hba hda, ← cos_oangle_eq_cos_angle hbc hdc,
    hsum, Real.Angle.cos_add_pi, add_neg_cancel]

private theorem product_eq_radius_sq_of_opposite_cos {a c r : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hr : 0 < r)
    (h : (a ^ 2 - r ^ 2) / (r ^ 2 + a ^ 2) + (c ^ 2 - r ^ 2) / (r ^ 2 + c ^ 2) = 0) :
    a * c = r ^ 2 := by
  have h₁ : r ^ 2 + a ^ 2 ≠ 0 := by positivity
  have h₂ : r ^ 2 + c ^ 2 ≠ 0 := by positivity
  field_simp [h₁, h₂] at h
  have hs : (a * c) ^ 2 = (r ^ 2) ^ 2 := by
    linear_combination h / 2
  exact (sq_eq_sq₀ (mul_nonneg ha hc) (sq_nonneg r)).mp hs

private theorem norm_sq_of_orthonormal_pair (ρ : Orientation ℝ V (Fin 2))
    {u n : V} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (h : ⟪u, n⟫ = 0) (v : V) :
    ‖v‖ ^ 2 = ⟪u, v⟫ ^ 2 + ⟪n, v⟫ ^ 2 := by
  have h₁ := ρ.inner_sq_add_areaForm_sq u n
  rw [h, zero_pow (by decide : 2 ≠ 0), zero_add, hu, hn, one_pow, one_mul] at h₁
  have h₂ := ρ.inner_sq_add_areaForm_sq u v
  rw [hu, one_pow, one_mul] at h₂
  have h₃ := ρ.inner_mul_inner_add_areaForm_mul_areaForm u n v
  rw [h, zero_mul, zero_add, hu, one_pow, one_mul] at h₃
  rw [h₃.symm, mul_pow, h₁, one_mul]
  exact h₂.symm

omit [Fact (Module.finrank ℝ V = 2)] in
private theorem twice_inner_unit_chord {s : Sphere P} {a b : P}
    (ha : a ∈ s) (hb : b ∈ s) (hne : b ≠ a) :
    2 * ⟪NormedSpace.normalize (b -ᵥ a : V), (s.center -ᵥ a : V)⟫ = dist a b := by
  let u : V := NormedSpace.normalize (b -ᵥ a : V)
  let v : V := s.center -ᵥ a
  let d := dist a b
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize (vsub_ne_zero.mpr hne)
  have hd : 0 < d := dist_pos.mpr hne.symm
  have hdu : (b -ᵥ a : V) = d • u := by
    rw [show d = ‖(b -ᵥ a : V)‖ from dist_eq_norm_vsub' V a b]
    exact (NormedSpace.norm_smul_normalize _).symm
  have heq : ‖v‖ ^ 2 = ‖v - d • u‖ ^ 2 := by
    rw [← hdu, show v - (b -ᵥ a : V) = (s.center -ᵥ b : V) from vsub_sub_vsub_cancel_right _ _ _]
    rw [← dist_eq_norm_vsub V, ← dist_eq_norm_vsub V, dist_comm s.center a,
      dist_comm s.center b, mem_sphere.mp ha, mem_sphere.mp hb]
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hd, hu, mul_one,
    real_inner_smul_right, real_inner_comm u v] at heq
  have hzero : d * (2 * ⟪u, v⟫ - d) = 0 := by
    linear_combination heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hd.ne')

omit [Fact (Module.finrank ℝ V = 2)] in
private theorem unit_ab_reverse (a b : P) :
    NormedSpace.normalize (a -ᵥ b : V) = -NormedSpace.normalize (b -ᵥ a : V) := by
  rw [← neg_vsub_eq_vsub_rev b a, NormedSpace.normalize_neg]

private theorem contact_dist_pos {s : Sphere P} {a b d t q : P}
    (ρ : Orientation ℝ V (Fin 2)) (hr : 0 < s.radius) (hb : b ≠ a) (hd : d ≠ a)
    (hn : ¬ Collinear ℝ ({a, b, d} : Set P))
    (ht : s.IsTangentAt t line[ℝ, a, b]) (hq : s.IsTangentAt q line[ℝ, a, d])
    (htb : Wbtw ℝ a t b) (hqd : Wbtw ℝ a q d) : 0 < dist a t := by
  apply lt_of_le_of_ne dist_nonneg
  intro hzero
  have hcos := cos_vertex_angle_of_tangent_contacts ρ hr hb hd hn ht hq htb hqd
  have hr0 : s.radius ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  rw [← hzero, zero_pow (by decide : 2 ≠ 0), add_zero, zero_sub, neg_div,
    div_self hr0] at hcos
  have ht' : ∠ b a d = Real.pi := EuclideanGeometry.cos_eq_neg_one_iff_angle_eq_pi.mp hcos
  have hcol := (angle_eq_pi_iff_sbtw.mp ht').wbtw.collinear
  exact hn (by simpa only [Set.insert_comm b a] using hcol)

private theorem fuss_of_contact_coordinates (ρ : Orientation ℝ V (Fin 2))
    {s i : Sphere P} {a b c t q : P}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hba : b ≠ a) (hcb : c ≠ b) (hn : ¬ Collinear ℝ ({b, a, c} : Set P))
    (hr : 0 < i.radius) (ht : i.IsTangentAt t line[ℝ, a, b]) (hq : i.IsTangentAt q line[ℝ, b, c])
    (htb : Wbtw ℝ a t b) (hqc : Wbtw ℝ b q c)
    (ha' : 0 < dist a t) (hb' : 0 < dist b t)
    (hprod : dist a t * dist c q = i.radius ^ 2) :
    dist i.center s.center ^ 2 < s.radius ^ 2 ∧
      (s.radius ^ 2 - dist i.center s.center ^ 2) ^ 2 =
        2 * i.radius ^ 2 * (s.radius ^ 2 + dist i.center s.center ^ 2) := by
  let α := dist a t
  let β := dist b t
  let γ := dist c q
  let r := i.radius
  let u : V := NormedSpace.normalize (b -ᵥ a : V)
  let n : V := NormedSpace.normalize (i.center -ᵥ t : V)
  let w : V := NormedSpace.normalize (c -ᵥ b : V)
  let v : V := s.center -ᵥ t
  let x := ⟪u, v⟫
  let y := ⟪n, v⟫
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize (vsub_ne_zero.mpr hba)
  have hw : ‖w‖ = 1 := NormedSpace.norm_normalize (vsub_ne_zero.mpr hcb)
  have hnrm : ‖(i.center -ᵥ t : V)‖ = r := by
    rw [← dist_eq_norm_vsub V, dist_comm i.center t]
    exact mem_sphere.mp ht.mem_sphere
  have hnr : (i.center -ᵥ t : V) = r • n := by
    rw [← hnrm]
    exact (NormedSpace.norm_smul_normalize _).symm
  have hnu : ‖n‖ = 1 := by
    apply NormedSpace.norm_normalize
    rw [← norm_ne_zero_iff, hnrm]
    exact hr.ne'
  have horth : ⟪u, n⟫ = 0 := by
    have h₁ := ht.inner_left_eq_zero_of_mem (left_mem_affineSpan_pair ℝ a b)
    have h₂ := ht.inner_left_eq_zero_of_mem (right_mem_affineSpan_pair ℝ a b)
    have ht' : ⟪(b -ᵥ a : V), (t -ᵥ i.center : V)⟫ = 0 := by
      rw [← vsub_sub_vsub_cancel_right b a t, inner_sub_left, h₂, h₁, sub_self]
    unfold u n NormedSpace.normalize
    rw [← neg_vsub_eq_vsub_rev t i.center, real_inner_smul_left, real_inner_smul_right,
      inner_neg_right, ht']; ring
  have hta : (t -ᵥ a : V) = α • u := vsub_eq_dist_smul_unit_of_wbtw htb
  have hbt : (b -ᵥ t : V) = β • u := by
    rw [← neg_vsub_eq_vsub_rev t b, vsub_eq_dist_smul_unit_of_wbtw htb.symm,
      unit_ab_reverse a b, smul_neg, neg_neg]
  have hab' : dist a b = α + β := by
    rw [← htb.dist_add_dist, dist_comm t b]
  have hbc' : dist b c = β + γ := by
    rw [← hqc.dist_add_dist, dist_comm q c]
    have h := ht.dist_eq_of_mem_of_mem hq (right_mem_affineSpan_pair ℝ a b)
      (left_mem_affineSpan_pair ℝ b c)
    dsimp only [β, γ]
    rw [h]
  have hxa : (s.center -ᵥ a : V) = v + α • u := by
    rw [← hta, vsub_add_vsub_cancel]
  have hxb : (s.center -ᵥ b : V) = v - β • u := by
    rw [← hbt]
    exact (vsub_sub_vsub_cancel_right s.center b t).symm
  have hni : (s.center -ᵥ i.center : V) = v - r • n := by
    rw [← hnr]
    exact (vsub_sub_vsub_cancel_right s.center i.center t).symm
  have hic : (i.center -ᵥ b : V) = r • n - β • u := by
    rw [← hnr, ← hbt]
    exact (vsub_sub_vsub_cancel_right i.center b t).symm
  have hselfu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hselfn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hnu, one_pow]
  have htorth : ⟪n, u⟫ = 0 := by rw [real_inner_comm, horth]
  have hx : 2 * x = β - α := by
    have he := twice_inner_unit_chord ha hb hba
    change 2 * ⟪u, (s.center -ᵥ a : V)⟫ = _ at he
    rw [hxa, inner_add_right, real_inner_smul_right, hselfu, mul_one, hab'] at he
    change 2 * x = _
    linarith only [he]
  have hy : 4 * β * r * y = (β + γ) * (β ^ 2 + r ^ 2) +
      (α + β) * (r ^ 2 - β ^ 2) := by
    let p : V := i.center -ᵥ b
    have hp : ‖p‖ ^ 2 = β ^ 2 + r ^ 2 := by
      have h := ht.dist_sq_eq_of_mem (right_mem_affineSpan_pair ℝ a b)
      rw [dist_comm b i.center, dist_eq_norm_vsub V, add_comm] at h
      exact h
    have hp0 : p ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hp
      nlinarith [sq_pos_of_pos hr]
    have hun : ‖-u‖ = 1 := by rw [norm_neg, hu]
    have hne : -u ≠ w := by
      rw [← unit_ab_reverse a b]
      exact unit_rays_ne hn
    have hb1 : ⟪p, -u⟫ = β := by
      rw [← unit_ab_reverse a b]
      exact inner_unit_ray_eq_dist_of_tangent (by rwa [AffineSubspace.affineSpan_pair_comm])
        htb.symm hba.symm
    have hb2 : ⟪p, w⟫ = β := by
      have h := ht.dist_eq_of_mem_of_mem hq (right_mem_affineSpan_pair ℝ a b)
        (left_mem_affineSpan_pair ℝ b c)
      change _ = dist b t
      rw [h]
      exact inner_unit_ray_eq_dist_of_tangent hq hqc hcb
    have hsum := unit_sum_of_inner_eq ρ hp0 hun hw hne hb1 hb2
    have hws : w = u + (2 * β / (β ^ 2 + r ^ 2)) • p := by
      rw [hp] at hsum
      rw [← hsum]
      abel
    have hz := twice_inner_unit_chord hb hc hcb
    change 2 * ⟪w, (s.center -ᵥ b : V)⟫ = _ at hz
    have hdotu : ⟪u, (s.center -ᵥ b : V)⟫ = x - β := by
      rw [hxb, inner_sub_right, real_inner_smul_right, hselfu, mul_one]
    have hdotn : ⟪n, (s.center -ᵥ b : V)⟫ = y := by
      rw [hxb, inner_sub_right, real_inner_smul_right, htorth, mul_zero, sub_zero]
    have hdotp : ⟪p, (s.center -ᵥ b : V)⟫ = r * y - β * (x - β) := by
      rw [show p = r • n - β • u from hic, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left, hdotn, hdotu]
    rw [hws, inner_add_left, real_inner_smul_left, hdotu, hdotp, hbc'] at hz
    have hden : β ^ 2 + r ^ 2 ≠ 0 := by positivity
    field_simp [hden] at hz
    linear_combination hz - (r ^ 2 - β ^ 2) * hx
  have hs2 : s.radius ^ 2 = (x + α) ^ 2 + y ^ 2 := by
    rw [← mem_sphere.mp ha, dist_comm a s.center, dist_eq_norm_vsub V, hxa,
      norm_sq_of_orthonormal_pair ρ hu hnu horth, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, hselfu, htorth, mul_one, mul_zero, add_zero]
  have hd2 : dist i.center s.center ^ 2 = x ^ 2 + (y - r) ^ 2 := by
    rw [dist_comm i.center s.center, dist_eq_norm_vsub V, hni,
      norm_sq_of_orthonormal_pair ρ hu hnu horth, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, horth, hselfn, mul_zero, sub_zero, mul_one]
  rw [hs2, hd2]
  exact fuss_algebra ha' hb' hr hprod hx hy

omit [Fact (Module.finrank ℝ V = 2)] in
private theorem sphere_not_collinear_of_mem_distinct {s : Sphere P} {a b c : P}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear ℝ ({a, b, c} : Set P) :=
  affineIndependent_iff_not_collinear_set.mp
    ((cospherical_iff_exists_sphere.mpr ⟨s, Set.Subset.rfl⟩).affineIndependent_of_mem_of_ne
      ha hb hc hab hac hbc)

/-- If four distinct vertices on an outer circle have strictly crossing diagonals and a
positive-radius incircle tangent to the closed sides, then the distance `x` between the
centers is less than the outer radius `R`, and `(R² - x²)² = 2r² (R² + x²)` for inner radius
`r`. These are the forward strict inclusion of the inner center and the radius identity in
Fuss's theorem. -/
theorem fuss_center_dist_and_radius_identity {outer inner : Sphere P} {a b c d p : P}
    (hdistinct : Function.Injective ![a, b, c, d])
    (ha : a ∈ outer) (hb : b ∈ outer) (hc : c ∈ outer) (hd : d ∈ outer)
    (hac : Sbtw ℝ a p c) (hbd : Sbtw ℝ b p d)
    (hinc : inner.IsQuadrilateralIncircle a b c d) :
    let x := dist inner.center outer.center
    x < outer.radius ∧
      (outer.radius ^ 2 - x ^ 2) ^ 2 = 2 * inner.radius ^ 2 * (outer.radius ^ 2 + x ^ 2) := by
  have hdim : Module.finrank ℝ V = 2 := Fact.out
  let _ : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ hdim
  let ρ : Orientation ℝ V (Fin 2) := (Module.finBasisOfFinrankEq ℝ V hdim).orientation
  let _ : Oriented ℝ V (Fin 2) := ⟨ρ⟩
  have hba : b ≠ a := hdistinct.ne (by decide : (1 : Fin 4) ≠ 0)
  have hda : d ≠ a := hdistinct.ne (by decide : (3 : Fin 4) ≠ 0)
  have hbc : b ≠ c := hdistinct.ne (by decide : (1 : Fin 4) ≠ 2)
  have hdc : d ≠ c := hdistinct.ne (by decide : (3 : Fin 4) ≠ 2)
  have hbd' : b ≠ d := hdistinct.ne (by decide : (1 : Fin 4) ≠ 3)
  have hca : c ≠ a := hdistinct.ne (by decide : (2 : Fin 4) ≠ 0)
  obtain ⟨t, ht, htb⟩ := hinc.side_ab
  obtain ⟨q, hq, hqc⟩ := hinc.side_bc
  obtain ⟨u, hu, hud⟩ := hinc.side_cd
  obtain ⟨v, hv, hva⟩ := hinc.side_da
  have hv' : inner.IsTangentAt v line[ℝ, a, d] := by
    rwa [AffineSubspace.affineSpan_pair_comm]
  have ht' : inner.IsTangentAt t line[ℝ, b, a] := by
    rwa [AffineSubspace.affineSpan_pair_comm]
  have hq' : inner.IsTangentAt q line[ℝ, c, b] := by
    rwa [AffineSubspace.affineSpan_pair_comm]
  have hnA := sphere_not_collinear_of_mem_distinct ha hb hd hba.symm hda.symm hbd'
  have hnB := sphere_not_collinear_of_mem_distinct hb ha hc hba hbc hca.symm
  have hnC := sphere_not_collinear_of_mem_distinct hc hb hd hbc.symm hdc.symm hbd'
  have hr := hinc.radius_pos
  have hAp := contact_dist_pos ρ hr hba hda hnA ht hv' htb hva.symm
  have hBp := contact_dist_pos ρ hr hba.symm hbc.symm hnB ht' hq htb.symm hqc
  have hprod := cos_opposite_angles_sum_zero outer ha hb hc hd hba hda hbc hdc hbd' hac hbd
  rw [cos_vertex_angle_of_tangent_contacts ρ hr hba hda hnA ht hv' htb hva.symm,
    cos_vertex_angle_of_tangent_contacts ρ hr hbc hdc hnC hq' hu hqc.symm hud] at hprod
  have hprod' := product_eq_radius_sq_of_opposite_cos dist_nonneg dist_nonneg hr hprod
  obtain ⟨h, e⟩ := fuss_of_contact_coordinates ρ ha hb hc hba hbc.symm hnB hr ht hq htb hqc
    hAp hBp hprod'
  exact ⟨(sq_lt_sq₀ dist_nonneg (radius_nonneg_of_mem ha)).mp h, e⟩

/-- For a convex bicentric quadrilateral in a real Euclidean plane, with circumradius `R`,
inradius `r` and distance `x` between the centers, the sum of the inverse squares of `R - x`
and `R + x` is the inverse square of `r`. In particular `√2 * r ≤ R`. -/
theorem fuss_theorem {outer inner : Sphere P} {a b c d p : P}
    (hdistinct : Function.Injective ![a, b, c, d])
    (ha : a ∈ outer) (hb : b ∈ outer) (hc : c ∈ outer) (hd : d ∈ outer)
    (hac : Sbtw ℝ a p c) (hbd : Sbtw ℝ b p d)
    (hinc : inner.IsQuadrilateralIncircle a b c d) :
    let x := dist inner.center outer.center
    1 / (outer.radius - x) ^ 2 + 1 / (outer.radius + x) ^ 2 = 1 / inner.radius ^ 2 ∧
      Real.sqrt 2 * inner.radius ≤ outer.radius := by
  obtain ⟨h, e⟩ := fuss_center_dist_and_radius_identity hdistinct ha hb hc hd hac hbd hinc
  let x := dist inner.center outer.center
  let R := outer.radius
  let r := inner.radius
  have hx : 0 ≤ x := dist_nonneg
  have hRp : 0 < R := lt_of_le_of_lt hx h
  have hp : 0 < r := hinc.radius_pos
  have h₁ : R - x ≠ 0 := (sub_pos.mpr h).ne'
  have h₂ : R + x ≠ 0 := (add_pos_of_pos_of_nonneg hRp hx).ne'
  have h₃ : r ≠ 0 := hp.ne'
  change (R ^ 2 - x ^ 2) ^ 2 = 2 * r ^ 2 * (R ^ 2 + x ^ 2) at e
  dsimp only
  constructor
  · change 1 / (R - x) ^ 2 + 1 / (R + x) ^ 2 = 1 / r ^ 2
    field_simp [h₁, h₂, h₃]
    linear_combination -e
  · change Real.sqrt 2 * r ≤ R
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hp.le) hRp.le).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hK : 0 ≤ R ^ 2 - x ^ 2 :=
      sub_nonneg.mpr ((sq_le_sq₀ hx hRp.le).mpr h.le)
    have hKl : R ^ 2 - x ^ 2 ≤ R ^ 2 := sub_le_self _ (sq_nonneg _)
    have hsq := (sq_le_sq₀ hK (sq_nonneg R)).mpr hKl
    have hR₂ : 0 < R ^ 2 := sq_pos_of_pos hRp
    apply (le_of_mul_le_mul_right · hR₂)
    calc
      (2 * r ^ 2) * R ^ 2 ≤ 2 * r ^ 2 * (R ^ 2 + x ^ 2) := by
        gcongr
        exact le_add_of_nonneg_right (sq_nonneg x)
      _ = (R ^ 2 - x ^ 2) ^ 2 := e.symm
      _ ≤ R ^ 2 * R ^ 2 := by simpa only [pow_two (R ^ 2)] using hsq

end EuclideanGeometry.Sphere
