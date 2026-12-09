/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Geometry.Euclidean.Simplex
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Euclidean.Angle.Incenter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Geometry.Euclidean.OrthicTriangle


/-!
# Fagnano's problem

`Affine.Triangle.fagnano_problem` states two results in a two-dimensional real Euclidean
affine space. First, the orthic triangle of an acute triangle has perimeter at most that
of every triangle inscribed with one vertex on each closed side. Second, if the angle at
`t.points 0` is right or obtuse, then twice the distance from that vertex to the foot of
its altitude is strictly less than the perimeter of every triangle inscribed with
vertices in the open sides.
The proof uses supporting inner products at the altitude feet and a reflection bound.

## Main results

* `Affine.Triangle.fagnano_problem`

## References

* Roger A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle
  and the Circle*, Houghton Mifflin, Boston, 1929, §264, pp. 168–169,
  https://archive.org/details/bwb_P9-AFM-481.
* Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, §9.1, p. 71,
  https://kskedlaya.org/geometryunbound/gu-060118.pdf.
* Wikipedia, *Fagnano's problem*, revision 1369812966,
  https://en.wikipedia.org/w/index.php?title=Fagnano%27s_problem&oldid=1369812966.
-/

public section

open EuclideanGeometry InnerProductGeometry
open scoped RealInnerProductSpace

namespace Affine.Triangle

private theorem strict_projection_pair {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (n x y z : V) (hn : ‖n‖ = 1)
    (hy : ⟪n, y⟫ < 0) (hz : ⟪n, z⟫ < 0) (hyz : ⟪y, z⟫ ≤ 0) :
    ⟪n, y - x⟫ + ⟪n, z - x⟫ < ‖y - x‖ + ‖z - x‖ := by
  have h₁ := real_inner_le_norm n (y - x)
  have h₂ := real_inner_le_norm n (z - x)
  rw [hn, one_mul] at h₁ h₂
  by_contra h
  have he₁ : ⟪n, y - x⟫ = ‖y - x‖ := by linarith
  have he₂ : ⟪n, z - x⟫ = ‖z - x‖ := by linarith
  have hv₁ : y - x = ‖y - x‖ • n := by
    have he := (inner_eq_norm_mul_iff_real).mp (he₁.trans (by rw [hn, one_mul]))
    simpa only [hn, one_smul] using he.symm
  have hv₂ : z - x = ‖z - x‖ • n := by
    have he := (inner_eq_norm_mul_iff_real).mp (he₂.trans (by rw [hn, one_mul]))
    simpa only [hn, one_smul] using he.symm
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hdiff : y - z = (⟪n, y⟫ - ⟪n, z⟫) • n := by
    have hd : y - z = (‖y - x‖ - ‖z - x‖) • n := by
      calc
        y - z = (y - x) - (z - x) := by abel
        _ = ‖y - x‖ • n - ‖z - x‖ • n := congrArg₂ (· - ·) hv₁ hv₂
        _ = _ := (sub_smul _ _ _).symm
    rw [inner_sub_right] at he₁ he₂
    convert hd using 1; congr 1; linarith
  have hw : 0 ≤ ⟪y - ⟪n, y⟫ • n, y - ⟪n, y⟫ • n⟫ := real_inner_self_nonneg
  have hz' : z = y - (⟪n, y⟫ - ⟪n, z⟫) • n := by rw [← hdiff]; abel
  rw [hz', inner_sub_right, real_inner_smul_right, real_inner_comm y n] at hyz
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm y n, hnn, mul_one] at hw
  have hp : 0 < ⟪n, y⟫ * ⟪n, z⟫ := mul_pos_of_neg_of_neg hy hz
  rw [real_inner_comm y n] at hp
  nlinarith
private theorem nonacute_vector_bound {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (n x b c : V) (h s r : ℝ)
    (hn : ‖n‖ = 1) (hh : 0 < h) (hs : 0 < s) (hr : 0 < r)
    (hx : ⟪n, x⟫ = -h) (hb : ⟪n, b⟫ = -h) (hc : ⟪n, c⟫ = -h)
    (hbc : ⟪b, c⟫ ≤ 0) :
    2 * h < ‖s • c - x‖ + ‖s • c - r • b‖ + ‖r • b - x‖ := by
  let m := (ℝ ∙ b).reflection n
  have hm : ‖m‖ = 1 := ((ℝ ∙ b).reflection.norm_map n).trans hn
  have hb₀ : b ≠ 0 := by intro h₀; simp [h₀] at hb; linarith
  have hb₂ : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hb₀)
  have hmb : ⟪m, b⟫ = -h := by
    dsimp [m]
    rw [Submodule.reflection_singleton_apply]
    simp only [two_smul, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm n b, hb]
    change (-h / ‖b‖ ^ 2) * ‖b‖ ^ 2 + (-h / ‖b‖ ^ 2) * ‖b‖ ^ 2 - -h = -h
    field_simp
    ring
  have hmc : h ≤ ⟪m, c⟫ := by
    have hp : 0 ≤ (-h / ‖b‖ ^ 2) * ⟪b, c⟫ :=
      mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (sq_nonneg _)) hbc
    dsimp [m]
    rw [Submodule.reflection_singleton_apply]
    simp only [two_smul, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_comm n b, hb, hc]
    change h ≤ (-h / ‖b‖ ^ 2) * ⟪b, c⟫ + (-h / ‖b‖ ^ 2) * ⟪b, c⟫ - -h
    linarith
  have hpair := strict_projection_pair n x (s • c) (r • b) hn
    (by rw [real_inner_smul_right, hc]; exact mul_neg_of_pos_of_neg hs (neg_neg_of_pos hh))
    (by rw [real_inner_smul_right, hb]; exact mul_neg_of_pos_of_neg hr (neg_neg_of_pos hh))
    (by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm b c]
      exact mul_nonpos_of_nonneg_of_nonpos hs.le
        (mul_nonpos_of_nonneg_of_nonpos hr.le hbc))
  have hmid := real_inner_le_norm m (s • c - r • b)
  rw [hm, one_mul, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hmb] at hmid
  have hmc' := mul_le_mul_of_nonneg_left hmc hs.le
  simp only [inner_sub_right, real_inner_smul_right, hc, hb, hx] at hpair
  linarith
private theorem bisector_orthogonal {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (hdim : Module.finrank ℝ V = 2) (u v o w : V)
    (hu : u ≠ 0) (hv : v ≠ 0) (ho : o ≠ 0)
    (huv : InnerProductGeometry.angle u v ≠ 0)
    (hangle : InnerProductGeometry.angle u o = InnerProductGeometry.angle o v)
    (how : ⟪o, w⟫ = 0) :
    ⟪‖u‖⁻¹ • u + ‖v‖⁻¹ • v, w⟫ = 0 := by
  let a := ‖u‖⁻¹ • u
  let b := ‖v‖⁻¹ • v
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have ha : ‖a‖ = 1 := by simp [a, norm_smul, hu'.ne']
  have hb : ‖b‖ = 1 := by simp [b, norm_smul, hv'.ne']
  have hab : a - b ≠ 0 := by
    intro h
    have heq := sub_eq_zero.mp h
    have he : InnerProductGeometry.angle a b = 0 := by
      rw [← heq, angle_self (by intro h₀; simp [h₀] at ha)]
    apply huv
    simpa only [a, b, InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr hu'),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr hv')] using he
  have hoa : ⟪o, a⟫ = Real.cos (InnerProductGeometry.angle u o) * ‖o‖ := by
    have h := cos_angle_mul_norm_mul_norm u o
    dsimp [a]
    rw [real_inner_smul_right, real_inner_comm u o, ← h]
    field_simp
  have hob : ⟪o, b⟫ = Real.cos (InnerProductGeometry.angle o v) * ‖o‖ := by
    have h := cos_angle_mul_norm_mul_norm o v
    dsimp [b]
    rw [real_inner_smul_right, ← h]
    field_simp
  have hod : ⟪a - b, o⟫ = 0 := by
    rw [real_inner_comm o (a - b), inner_sub_right, hoa, hob, hangle, sub_self]
  have had : ⟪a - b, a + b⟫ = 0 := by
    rw [real_inner_comm (a + b) (a - b), real_inner_add_sub_eq_zero_iff]
    exact ha.trans hb.symm
  let : Fact (Module.finrank ℝ V = 2) := ⟨hdim⟩
  have hs := Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hab ho had hod
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hs
  change ⟪a + b, w⟫ = 0
  rw [← hr, real_inner_smul_left, how, mul_zero]
private theorem side_height_inner {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (t : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (X : P) (hX : X ∈ affineSegment ℝ (t.points j) (t.points k)) :
    ⟪(X -ᵥ t.points i : V), (t.points i -ᵥ t.altitudeFoot i : V)⟫ = -t.height i ^ 2 := by
  have hb : ⟪(t.points j -ᵥ t.points i : V), (t.points i -ᵥ t.altitudeFoot i : V)⟫ =
      -t.height i ^ 2 := by
    rw [← neg_vsub_eq_vsub_rev (t.points i) (t.points j), inner_neg_left,
      t.inner_vsub_vsub_altitudeFoot_eq_height_sq hij]
  have hc : ⟪(t.points k -ᵥ t.points i : V), (t.points i -ᵥ t.altitudeFoot i : V)⟫ =
      -t.height i ^ 2 := by
    rw [← neg_vsub_eq_vsub_rev (t.points i) (t.points k), inner_neg_left,
      t.inner_vsub_vsub_altitudeFoot_eq_height_sq hik]
  obtain ⟨r, _, rfl⟩ := hX
  rw [AffineMap.lineMap_vsub, AffineMap.lineMap_apply_module', inner_add_left,
    real_inner_smul_left, inner_sub_left, hb, hc, sub_self, mul_zero, zero_add]
private theorem orthic_stationary {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (hdim : Module.finrank ℝ V = 2) (t : Affine.Triangle ℝ P) (ht : t.AcuteAngled)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (X : P) (hX : X ∈ affineSegment ℝ (t.points j) (t.points k)) :
    ⟪‖(t.altitudeFoot j -ᵥ t.altitudeFoot i : V)‖⁻¹ •
        (t.altitudeFoot j -ᵥ t.altitudeFoot i : V) +
      ‖(t.altitudeFoot k -ᵥ t.altitudeFoot i : V)‖⁻¹ •
        (t.altitudeFoot k -ᵥ t.altitudeFoot i : V),
      (X -ᵥ t.altitudeFoot i : V)⟫ = 0 := by
  let s := t.orthicTriangle ht
  have hO : s.incenter = t.orthocenter := (t.orthocenter_eq_orthicTriangle_incenter ht).symm
  have hu : (s.points j -ᵥ s.points i : V) ≠ 0 :=
    vsub_ne_zero.mpr (s.independent.injective.ne hij.symm)
  have hv : (s.points k -ᵥ s.points i : V) ≠ 0 :=
    vsub_ne_zero.mpr (s.independent.injective.ne hik.symm)
  have ho : (s.incenter -ᵥ s.points i : V) ≠ 0 := vsub_ne_zero.mpr (s.incenter_ne_point i)
  have huv : ∠ (s.points j) (s.points i) (s.points k) ≠ 0 :=
    angle_ne_zero_of_not_collinear ((affineIndependent_iff_not_collinear_of_ne
      hij.symm hjk hik).mp s.independent)
  have ha := s.angle_incenter hij hik hjk
  have hs : ⟪(X -ᵥ t.altitudeFoot i : V), (t.points i -ᵥ t.altitudeFoot i : V)⟫ = 0 := by
    rw [← vsub_add_vsub_cancel X (t.points i) (t.altitudeFoot i), inner_add_left,
      side_height_inner t hij hik X hX, real_inner_self_eq_norm_sq]
    rw [← dist_eq_norm_vsub V]
    change -t.height i ^ 2 + t.height i ^ 2 = 0
    ring
  have hmem := t.orthocenter_mem_altitude (i₁ := i)
  rw [← t.affineSpan_pair_altitudeFoot_eq_altitude i] at hmem
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
  have how : ⟪(s.incenter -ᵥ s.points i : V), (X -ᵥ s.points i : V)⟫ = 0 := by
    rw [hO, t.orthicTriangle_points ht, ← hr, AffineMap.lineMap_vsub_left,
      real_inner_smul_left, real_inner_comm (X -ᵥ t.altitudeFoot i : V)
        (t.points i -ᵥ t.altitudeFoot i : V), hs, mul_zero]
  simpa only [s, t.orthicTriangle_points ht] using
    bisector_orthogonal hdim (s.points j -ᵥ s.points i) (s.points k -ᵥ s.points i)
      (s.incenter -ᵥ s.points i) (X -ᵥ s.points i) hu hv ho huv ha how
private theorem perimeter_support {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (a b c x y z : V) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hx : ⟪‖a‖⁻¹ • a - ‖c‖⁻¹ • c, x⟫ = 0)
    (hy : ⟪‖b‖⁻¹ • b - ‖a‖⁻¹ • a, y⟫ = 0)
    (hz : ⟪‖c‖⁻¹ • c - ‖b‖⁻¹ • b, z⟫ = 0) :
    ‖a‖ + ‖b‖ + ‖c‖ ≤ ‖a + y - x‖ + ‖b + z - y‖ + ‖c + x - z‖ := by
  have ha' := norm_ne_zero_iff.mpr ha
  have hb' := norm_ne_zero_iff.mpr hb
  have hc' := norm_ne_zero_iff.mpr hc
  have h₁ := real_inner_le_norm (‖a‖⁻¹ • a) (a + y - x)
  have h₂ := real_inner_le_norm (‖b‖⁻¹ • b) (b + z - y)
  have h₃ := real_inner_le_norm (‖c‖⁻¹ • c) (c + x - z)
  simp only [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha', inv_mul_cancel₀ hb',
    inv_mul_cancel₀ hc', one_mul, inner_sub_right, inner_add_right,
    real_inner_smul_left, real_inner_self_eq_norm_mul_norm] at h₁ h₂ h₃
  simp only [inner_sub_left, real_inner_smul_left] at hx hy hz
  simp only [inv_mul_cancel_left₀ ha', inv_mul_cancel_left₀ hb',
    inv_mul_cancel_left₀ hc'] at h₁ h₂ h₃
  linarith

/-- **Fagnano's problem.** In a two-dimensional real Euclidean affine space, among all
triangles inscribed in an acute triangle, with one vertex on each closed side, the orthic
triangle has the least perimeter: with `A`, `B`, `C` the vertices `t.points 0 1 2`, `D`,
`E`, `F` the feet `t.altitudeFoot 0 1 2` of the three altitudes, and `X`, `Y`, `Z`
arbitrary points of the closed segments `BC`, `CA`, `AB`,
`|DE| + |EF| + |FD| ≤ |XY| + |YZ| + |ZX|`.

If instead the angle at `A` is right or obtuse, the degenerate pedal triangle of `A` with vertices
`D`, `A`, `A` has strictly smaller perimeter than every triangle inscribed with vertices in the open
sides `BC`, `CA`, `AB` (the closed sides minus their endpoints): `2 * |DA| < |XY| + |YZ| + |ZX|`.

Sources: For the right or obtuse case, see Roger A. Johnson, *Modern Geometry* (1929), §264, pp.
168–169, https://archive.org/details/bwb_P9-AFM-481; for the acute minimum, see Kiran S. Kedlaya,
*Geometry Unbound* (version of 17 January 2006), §9.1, p. 71,
https://kskedlaya.org/geometryunbound/gu-060118.pdf; Wikipedia, *Fagnano's problem*, revision
1369812966, https://en.wikipedia.org/w/index.php?title=Fagnano%27s_problem&oldid=1369812966. -/
public theorem fagnano_problem {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (_hdim : Module.finrank ℝ V = 2)
    (t : Affine.Triangle ℝ P) :
    (t.AcuteAngled →
      ∀ X ∈ affineSegment ℝ (t.points 1) (t.points 2),
      ∀ Y ∈ affineSegment ℝ (t.points 2) (t.points 0),
      ∀ Z ∈ affineSegment ℝ (t.points 0) (t.points 1),
        dist (t.altitudeFoot 0) (t.altitudeFoot 1) +
          dist (t.altitudeFoot 1) (t.altitudeFoot 2) +
          dist (t.altitudeFoot 2) (t.altitudeFoot 0) ≤
        dist X Y + dist Y Z + dist Z X) ∧
    (Real.pi / 2 ≤ ∠ (t.points 1) (t.points 0) (t.points 2) →
      ∀ X ∈ affineSegment ℝ (t.points 1) (t.points 2) \ {(t.points 1), (t.points 2)},
      ∀ Y ∈ affineSegment ℝ (t.points 2) (t.points 0) \ {(t.points 2), (t.points 0)},
      ∀ Z ∈ affineSegment ℝ (t.points 0) (t.points 1) \ {(t.points 0), (t.points 1)},
        2 * dist (t.altitudeFoot 0) (t.points 0) <
        dist X Y + dist Y Z + dist Z X)
    := by
  constructor
  · intro ht X hX Y hY Z hZ
    let D := t.altitudeFoot 0
    let E := t.altitudeFoot 1
    let F := t.altitudeFoot 2
    have h₀ := orthic_stationary _hdim t ht (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2) X hX
    have h₁ := orthic_stationary _hdim t ht (by decide : (1 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0) Y hY
    have h₂ := orthic_stationary _hdim t ht (by decide : (2 : Fin 3) ≠ 0)
      (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1) Z hZ
    have hFD : (F -ᵥ D : V) = -(D -ᵥ F : V) := (neg_vsub_eq_vsub_rev D F).symm
    have hDE : (D -ᵥ E : V) = -(E -ᵥ D : V) := (neg_vsub_eq_vsub_rev E D).symm
    have hEF : (E -ᵥ F : V) = -(F -ᵥ E : V) := (neg_vsub_eq_vsub_rev F E).symm
    change ⟪‖(E -ᵥ D : V)‖⁻¹ • (E -ᵥ D : V) +
      ‖(F -ᵥ D : V)‖⁻¹ • (F -ᵥ D : V), (X -ᵥ D : V)⟫ = 0 at h₀
    change ⟪‖(F -ᵥ E : V)‖⁻¹ • (F -ᵥ E : V) +
      ‖(D -ᵥ E : V)‖⁻¹ • (D -ᵥ E : V), (Y -ᵥ E : V)⟫ = 0 at h₁
    change ⟪‖(D -ᵥ F : V)‖⁻¹ • (D -ᵥ F : V) +
      ‖(E -ᵥ F : V)‖⁻¹ • (E -ᵥ F : V), (Z -ᵥ F : V)⟫ = 0 at h₂
    rw [hFD, norm_neg, smul_neg, ← sub_eq_add_neg] at h₀
    rw [hDE, norm_neg, smul_neg, ← sub_eq_add_neg] at h₁
    rw [hEF, norm_neg, smul_neg, ← sub_eq_add_neg] at h₂
    have hne (i j : Fin 3) (hij : i ≠ j) : (t.altitudeFoot i -ᵥ t.altitudeFoot j : V) ≠ 0 := by
      simpa only [t.orthicTriangle_points ht] using
        (vsub_ne_zero.mpr ((t.orthicTriangle ht).independent.injective.ne hij))
    have hp := perimeter_support (E -ᵥ D : V) (F -ᵥ E : V) (D -ᵥ F : V)
      (X -ᵥ D : V) (Y -ᵥ E : V) (Z -ᵥ F : V)
      (hne 1 0 (by decide)) (hne 2 1 (by decide)) (hne 0 2 (by decide)) h₀ h₁ h₂
    have hXY : (E -ᵥ D : V) + (Y -ᵥ E : V) - (X -ᵥ D : V) = (Y -ᵥ X : V) := by
      rw [add_comm, vsub_add_vsub_cancel, vsub_sub_vsub_cancel_right]
    have hYZ : (F -ᵥ E : V) + (Z -ᵥ F : V) - (Y -ᵥ E : V) = (Z -ᵥ Y : V) := by
      rw [add_comm, vsub_add_vsub_cancel, vsub_sub_vsub_cancel_right]
    have hZX : (D -ᵥ F : V) + (X -ᵥ D : V) - (Z -ᵥ F : V) = (X -ᵥ Z : V) := by
      rw [add_comm, vsub_add_vsub_cancel, vsub_sub_vsub_cancel_right]
    rw [hXY, hYZ, hZX] at hp
    simpa only [← dist_eq_norm_vsub V, dist_comm E D, dist_comm F E, dist_comm D F,
      dist_comm Y X, dist_comm Z Y, dist_comm X Z] using hp
  · intro ht X hX Y hY Z hZ
    let A := t.points 0
    let B := t.points 1
    let C := t.points 2
    let h := t.height 0
    let n := h⁻¹ • (A -ᵥ t.altitudeFoot 0 : V)
    have hh : 0 < h := t.height_pos 0
    have hnorm : ‖(A -ᵥ t.altitudeFoot 0 : V)‖ = h := (dist_eq_norm_vsub V _ _).symm
    have hn : ‖n‖ = 1 := by simp [n, norm_smul, hnorm, abs_of_pos hh, hh.ne']
    have hnx (W : P) (hW : W ∈ affineSegment ℝ B C) : ⟪n, (W -ᵥ A : V)⟫ = -h := by
      dsimp [n]
      rw [real_inner_smul_left, real_inner_comm (W -ᵥ A : V)
        (A -ᵥ t.altitudeFoot 0 : V), side_height_inner t (by decide : (0 : Fin 3) ≠ 1)
          (by decide : (0 : Fin 3) ≠ 2) W hW]
      change h⁻¹ * -h ^ 2 = -h
      field_simp
    have hbc : ⟪(B -ᵥ A : V), (C -ᵥ A : V)⟫ ≤ 0 :=
      inner_nonpos_iff_pi_div_two_le_angle.mpr ht
    have hY' : Sbtw ℝ A Y C := by
      refine ⟨?_, ?_, ?_⟩
      · change Y ∈ affineSegment ℝ A C
        rw [affineSegment_comm]
        exact hY.1
      · intro he
        exact hY.2 (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr he))
      · intro he
        exact hY.2 (Set.mem_insert_iff.mpr (Or.inl he))
    have hZ' : Sbtw ℝ A Z B := by
      refine ⟨hZ.1, ?_, ?_⟩
      · intro he
        exact hZ.2 (Set.mem_insert_iff.mpr (Or.inl he))
      · intro he
        exact hZ.2 (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr he))
    obtain ⟨s, hs, hYs⟩ := hY'.mem_image_Ioo
    obtain ⟨r, hr, hZr⟩ := hZ'.mem_image_Ioo
    have hYA : (Y -ᵥ A : V) = s • (C -ᵥ A : V) := by
      rw [← hYs, AffineMap.lineMap_vsub_left]
    have hZA : (Z -ᵥ A : V) = r • (B -ᵥ A : V) := by
      rw [← hZr, AffineMap.lineMap_vsub_left]
    have hp := nonacute_vector_bound n (X -ᵥ A : V) (B -ᵥ A : V) (C -ᵥ A : V)
      h s r hn hh hs.1 hr.1 (hnx X hX.1)
      (hnx B (left_mem_affineSegment ℝ B C))
      (hnx C (right_mem_affineSegment ℝ B C)) hbc
    rw [← hYA, ← hZA, vsub_sub_vsub_cancel_right, vsub_sub_vsub_cancel_right,
      vsub_sub_vsub_cancel_right] at hp
    simpa only [← dist_eq_norm_vsub V, h, Affine.Simplex.height,
      dist_comm (t.points 0) (t.altitudeFoot 0),
      dist_comm Y X] using hp

end Affine.Triangle
