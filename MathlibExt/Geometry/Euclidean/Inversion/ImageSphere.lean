/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Inversion.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Image of a sphere under inversion

A sphere missing the center of a positive-radius inversion maps bijectively to another
sphere missing that center. The image has an explicit center and radius. The sign of the
power of the inversion center determines the ray on which the image center lies.

The other configurations in the plane are already covered by Mathlib:
`image_inversion_sphere_dist_center` maps a circle of positive radius through `c` to a
perpendicular bisector together with `c` (or to just the bisector if `c` is removed from the
source); `image_inversion_perpBisector` maps a line missing `c` to a circle through `c` with `c`
removed; `image_inversion_affineSubspace_of_mem` maps a line through `c` to itself. Mathlib's
inversion fixes `c`.

## References

* K. S. Kedlaya, [*Geometry Unbound*](https://kskedlaya.org/geometryunbound/gu-060118.pdf),
  version of 17 January 2006, Theorem 10.1.2 (images of inversive circles).
* Roger A. Johnson, [*Modern Geometry: An Elementary Treatise on the Geometry of the Triangle
  and the Circle*](https://archive.org/details/moderngeometry0000unse_q5z5), Houghton Mifflin,
  1929, §71, pp. 49–51 (the signed homothety ratio and the relation between the centers).
-/

public section

open EuclideanGeometry
open scoped RealInnerProductSpace

namespace MathlibExt.Geometry.Euclidean

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- **Image of a circle under inversion.** In a real Euclidean affine space, invert about `c`
with radius `R > 0`. For the sphere of center `y` and radius `ρ > 0`, suppose `d = dist y c`
is not `ρ`. With `s = d² - ρ²`, the inversion is a bijection onto the sphere of center
`z = (R² / s) • (y -ᵥ c) +ᵥ c` and radius `r = R² * ρ / |s|`, and that sphere also misses `c`.
If `y = c`, then `z = c` and `r = R² / ρ`. Otherwise `z` is not the inverse of `y`: it is
on the ray from `c` through `y` for `ρ < d` and on the opposite ray for `d < ρ`.

Source: Roger A. Johnson, *Modern Geometry*, §71, pp. 49–51; K. S. Kedlaya, *Geometry Unbound*,
version of 17 January 2006, Theorem 10.1.2. -/
theorem bijOn_inversion_sphere_of_dist_ne {c y : P} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (hne : dist y c ≠ ρ) :
    let s := dist y c ^ 2 - ρ ^ 2
    let k := R ^ 2 / s
    let z := k • (y -ᵥ c) +ᵥ c
    let r := R ^ 2 * ρ / |s|
    Set.BijOn (inversion c R) (Metric.sphere y ρ) (Metric.sphere z r) ∧
      c ∉ Metric.sphere z r ∧
      (y = c → z = c ∧ r = R ^ 2 / ρ) ∧
      (y ≠ c → z ≠ inversion c R y ∧
        (ρ < dist y c → ∃ t : ℝ, 0 < t ∧ z = t • (y -ᵥ c) +ᵥ c) ∧
        (dist y c < ρ → ∃ t : ℝ, t < 0 ∧ z = t • (y -ᵥ c) +ᵥ c)) := by
  dsimp only
  let d := dist y c
  let s := d ^ 2 - ρ ^ 2
  let k := R ^ 2 / s
  let z := k • (y -ᵥ c) +ᵥ c
  let r := R ^ 2 * ρ / |s|
  change Set.BijOn (inversion c R) (Metric.sphere y ρ) (Metric.sphere z r) ∧ _
  have hd : 0 ≤ d := dist_nonneg
  have hpow : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ 2 = b ^ 2 → a = b :=
    fun ha hb h ↦ (sq_eq_sq₀ ha hb).mp h
  have hs : s ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (hpow hd hρ.le h)
  have hR2 : 0 < R ^ 2 := pow_pos hR _
  have hr : 0 < r := div_pos (mul_pos hR2 hρ) (abs_pos.mpr hs)
  have hk : k ≠ 0 := div_ne_zero hR2.ne' hs
  have hr' : r = |k| * ρ := by
    dsimp [r, k]
    rw [abs_div, abs_of_pos hR2, div_mul_eq_mul_div]
  have hz : c ∉ Metric.sphere z r := by
    rw [Metric.mem_sphere, dist_comm, show dist z c = |k| * d by
      rw [dist_eq_norm_vsub V, show z -ᵥ c = k • (y -ᵥ c) by simp [z],
        norm_smul, Real.norm_eq_abs, ← dist_eq_norm_vsub V]]
    rw [hr']
    exact fun h ↦ hne (mul_left_cancel₀ (abs_ne_zero.mpr hk) h)
  have hmem (x : P) : inversion c R x ∈ Metric.sphere z r ↔ x ∈ Metric.sphere y ρ := by
    by_cases hx : x = c
    · subst x
      simp only [inversion_self, hz, Metric.mem_sphere, dist_comm c y, hne]
    let e := dist x c
    have he : e ≠ 0 := dist_ne_zero.mpr hx
    let u : V := x -ᵥ c
    let v : V := y -ᵥ c
    have hu : ‖u‖ = e := (dist_eq_norm_vsub V x c).symm
    have hv : ‖v‖ = d := (dist_eq_norm_vsub V y c).symm
    have hsrc : dist x y ^ 2 = e ^ 2 + d ^ 2 - 2 * ⟪u, v⟫ := by
      rw [dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right x y c]
      change ‖u - v‖ ^ 2 = _
      rw [norm_sub_sq_real, hu, hv, real_inner_comm v u]
      ring
    have htgt : dist (inversion c R x) z ^ 2 - r ^ 2 =
        (R ^ 4 / (e ^ 2 * s)) * (dist x y ^ 2 - ρ ^ 2) := by
      rw [dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right (inversion c R x) z c,
        inversion_vsub_center, show z -ᵥ c = k • v by simp [z, v]]
      change ‖(R / e) ^ 2 • u - k • v‖ ^ 2 - r ^ 2 = _
      rw [norm_sub_sq_real, hr', hsrc]
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
        real_inner_smul_right, hu, hv, real_inner_comm v u]
      dsimp [k, s] at hs ⊢
      field_simp [he, hs]
      ring
    have hfactor : R ^ 4 / (e ^ 2 * s) ≠ 0 :=
      div_ne_zero (pow_ne_zero _ hR.ne') (mul_ne_zero (pow_ne_zero _ he) hs)
    simp only [Metric.mem_sphere]
    constructor
    · intro h
      rw [h, sub_self, eq_comm, mul_eq_zero, or_iff_right hfactor, sub_eq_zero] at htgt
      exact hpow dist_nonneg hρ.le htgt
    · intro h
      rw [h, sub_self, mul_zero, sub_eq_zero] at htgt
      exact hpow dist_nonneg hr.le htgt
  have hinv := inversion_involutive c hR.ne'
  refine ⟨⟨fun x hx ↦ (hmem x).2 hx, hinv.injective.injOn, ?_⟩, hz, ?_, ?_⟩
  · intro x hx
    refine ⟨inversion c R x, (hmem _).1 ?_, hinv x⟩
    rwa [hinv x]
  · intro hy
    have hs' : s = -(ρ ^ 2) := by simp [s, d, hy]
    refine ⟨by simp [hy], ?_⟩
    change R ^ 2 * ρ / |s| = R ^ 2 / ρ
    rw [hs', abs_neg, abs_of_nonneg (sq_nonneg ρ)]
    field_simp
  · intro hy
    refine ⟨?_, fun h ↦ ⟨k, div_pos hR2 (sub_pos.mpr ((sq_lt_sq₀ hρ.le hd).mpr h)), rfl⟩,
      fun h ↦ ⟨k, div_neg_of_pos_of_neg hR2 (sub_neg.mpr ((sq_lt_sq₀ hd hρ.le).mpr h)), rfl⟩⟩
    intro h
    have hd' : d ≠ 0 := dist_ne_zero.mpr hy
    have hv : (y -ᵥ c : V) ≠ 0 := vsub_ne_zero.mpr hy
    have hsmul := congrArg (fun w : P ↦ w -ᵥ c) h
    change z -ᵥ c = inversion c R y -ᵥ c at hsmul
    rw [show z -ᵥ c = k • (y -ᵥ c) by simp [z], inversion_vsub_center,
      ← sub_eq_zero, ← sub_smul, smul_eq_zero_iff_left hv, sub_eq_zero, div_pow] at hsmul
    have hsd : d ^ 2 = s := by
      exact mul_left_cancel₀ hR2.ne' ((div_eq_div_iff hs (pow_ne_zero _ hd')).mp hsmul)
    dsimp [s] at hsd
    nlinarith [sq_pos_of_pos hρ]

end MathlibExt.Geometry.Euclidean
