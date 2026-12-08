/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Hyperbolic.OrthoschemeVolume
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.IntervalCases

/-!
# Volumes of ideal polygon cones and ideal tetrahedra in the upper half-space

In the upper half-space model of hyperbolic `3`-space, with the volume
`UpperHalfSpace.hyperbolicVolume`, we compute the volume of the cone to `∞` over an ideal polygon
whose vertices lie on the unit circle, and in particular of ideal tetrahedra with one vertex at `∞`
over an acute triangle inscribed in the unit circle, in terms of the Lobachevsky function `Л`
(`Real.lobachevsky`).

## Main results

The new declarations are in the namespace `MathlibExt.Hyperbolic`; the names below are relative to
it (`UpperHalfSpace.hyperbolicVolume` is the existing root-level volume).

* `InscribedPolygon.IsHalfCentralAngles n θ`: the numbers `θ 0, …, θ (n - 1)` are the half central
  angles of a convex `n`-gon inscribed in the unit circle and containing the origin, with vertex
  arguments `InscribedPolygon.vertexAngle θ m`.
* `angles_inscribed_triangle`: each angle of a triangle inscribed in the unit circle is half the
  arc it intercepts, that is, the half central angle of the opposite side (the intercepted arc
  of an obtuse angle is more than a semicircle).
* `UpperHalfSpace.hyperbolicVolume_idealPolygonCone`: the cone to `∞` over such an ideal polygon
  (`UpperHalfSpace.idealPolygonCone`) has volume `∑ Л(θ k)`; for the regular `n`-gon this is
  `n Л(π/n)` (`UpperHalfSpace.hyperbolicVolume_regular_idealPolygonCone`).
* `UpperHalfSpace.hyperbolicVolume_idealTetrahedron_of_acute`: the ideal tetrahedron with vertices
  `∞` and the vertices of an acute triangle inscribed in the unit circle, in normal position (one
  vertex at `1`, the others counterclockwise), has volume `Л(α) + Л(β) + Л(γ)`, where `α, β, γ` are
  the angles of the triangle.

The polygon cone is cut along the vertical planes through the origin and the vertices into pieces,
each a rotated copy of the union of an orthoscheme `S_{θ,θ}` and its mirror image. Ideal
tetrahedra in other positions, and those over right or obtuse triangles, are not treated here.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 3rd ed., Graduate Texts in Mathematics
  149, Springer, 2019, §10.4 (volumes of ideal tetrahedra in terms of the Lobachevsky function).
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public noncomputable section

open Real MeasureTheory Filter Topology Set UpperHalfSpace
open scoped ENNReal

namespace MathlibExt.Hyperbolic

/-! ### Angles of a triangle inscribed in the unit circle -/

namespace InscribedPolygon

/-- For a polygon inscribed in the unit circle with first vertex `1` and with sides subtending the
central angles `2 θ 0, 2 θ 1, …` in turn, `vertexAngle θ m = 2 (θ 0 + ⋯ + θ (m - 1))` is the
argument of its `m`-th vertex. -/
def vertexAngle (θ : ℕ → ℝ) (m : ℕ) : ℝ := 2 * ∑ i ∈ Finset.range m, θ i

/-- `sideAngle θ k = vertexAngle θ k + θ k` is the arithmetic mean of `vertexAngle θ k` and
`vertexAngle θ (k + 1)`. When `0 < θ k < π`, it is the argument halfway along the counterclockwise
arc from the `k`-th to the `(k + 1)`-th vertex. When `θ` are the half central angles of a convex
polygon containing the origin (`InscribedPolygon.IsHalfCentralAngles n θ`) and `k < n`, it is the
direction, from the origin, of the midpoint of the `k`-th side; in general it need not be. -/
def sideAngle (θ : ℕ → ℝ) (k : ℕ) : ℝ := vertexAngle θ k + θ k

private theorem vertexAngle_succ (θ : ℕ → ℝ) (k : ℕ) : vertexAngle θ
    (k + 1) = vertexAngle θ k + 2 * θ k := by
  simp [vertexAngle, Finset.sum_range_succ]; ring

/-- The half central angles `θ 0, …, θ (n - 1)` of a convex `n`-gon inscribed in the unit circle
and containing the origin in its interior: each lies in `(0, π/2)`, and they add up to `π`, so that
the vertices `exp (i · vertexAngle θ m)` close up. -/
structure IsHalfCentralAngles (n : ℕ) (θ : ℕ → ℝ) : Prop where
  angle_pos : ∀ k < n, 0 < θ k
  angle_lt : ∀ k < n, θ k < π / 2
  sum_eq : ∑ i ∈ Finset.range n, θ i = π

private theorem IsHalfCentralAngles.pos {n : ℕ} {θ : ℕ → ℝ} (h : IsHalfCentralAngles n θ) :
    0 < n := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have := h.sum_eq
  rw [h0, Finset.sum_range_zero] at this
  exact pi_ne_zero this.symm

private theorem IsHalfCentralAngles.partial_le {n : ℕ} {θ : ℕ → ℝ} (h : IsHalfCentralAngles n θ)
    {m m' : ℕ} (hm : m ≤ m')
    (hm' : m' ≤ n) : ∑ i ∈ Finset.range m, θ i + ∑ i ∈ Finset.Ico m m', θ i =
      ∑ i ∈ Finset.range m', θ i ∧ 0 ≤ ∑ i ∈ Finset.Ico m m', θ i := by
  refine ⟨Finset.sum_range_add_sum_Ico _ hm, Finset.sum_nonneg fun i hi => ?_⟩
  have := Finset.mem_Ico.1 hi
  exact (h.angle_pos i (by omega)).le

private theorem IsHalfCentralAngles.vertexAngle_mono {n : ℕ} {θ : ℕ → ℝ}
    (h : IsHalfCentralAngles n θ) {m m' : ℕ}
    (hm : m ≤ m')
    (hm' : m' ≤ n) : vertexAngle θ m ≤ vertexAngle θ m' := by
  obtain ⟨e, hnn⟩ := h.partial_le hm hm'
  unfold vertexAngle; linarith

private theorem vertexAngle_zero (θ : ℕ → ℝ) : vertexAngle θ 0 = 0 := by simp [vertexAngle]

private theorem IsHalfCentralAngles.vertexAngle_n {n : ℕ} {θ : ℕ → ℝ}
    (h : IsHalfCentralAngles n θ) : vertexAngle θ n = 2 * π := by
  simp [vertexAngle, h.sum_eq]

private theorem cos_le_cos_of_mem {θ t : ℝ} (hθ : 0 ≤ θ) (h1 : θ ≤ t) (h2 : t ≤ 2 * π - θ) :
    Real.cos t ≤ Real.cos θ := by
  rcases le_total t π with ht | ht
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hθ ht h1
  · rw [show Real.cos t = Real.cos (2 * π - t) by rw [Real.cos_two_pi_sub]]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ (by linarith) (by linarith)

/-- The vertices of the inscribed polygon satisfy all the side inequalities: for `m ≤ n` and
`j < n`, `cos (vertexAngle θ m - sideAngle θ j) ≤ cos (θ j)`. -/
theorem IsHalfCentralAngles.vertex_cos_le {n : ℕ} {θ : ℕ → ℝ} (h : IsHalfCentralAngles n θ)
    {m j : ℕ}
    (hm : m ≤ n)
    (hj : j < n) : Real.cos (vertexAngle θ m - sideAngle θ j) ≤ Real.cos (θ j) := by
  have hθj := h.angle_pos j hj
  have hθj' := h.angle_lt j hj
  have hpi := pi_pos
  have hj1 : ∑ i ∈ Finset.range j, θ i + θ j ≤ π := by
    obtain ⟨e, hnn⟩ := h.partial_le (Nat.succ_le_of_lt hj) le_rfl
    rw [Finset.sum_range_succ] at e; rw [← h.sum_eq]; linarith
  rcases le_or_gt m j with hmj | hmj
  · obtain ⟨e, hnn⟩ := h.partial_le hmj hj.le
    have h0 : 0 ≤ ∑ i ∈ Finset.range m, θ i := (h.partial_le (Nat.zero_le m) hm).2.trans_eq
      (by simp)
    rw [← Real.cos_neg]
    apply cos_le_cos_of_mem hθj.le <;> (unfold sideAngle vertexAngle; linarith)
  · obtain ⟨e, hnn⟩ := h.partial_le (Nat.succ_le_of_lt hmj) hm
    have e2 : ∑ i ∈ Finset.range j.succ, θ i = ∑ i ∈ Finset.range j, θ i + θ j :=
      Finset.sum_range_succ _ _
    have h0j : 0 ≤ ∑ i ∈ Finset.range j, θ i := (h.partial_le (Nat.zero_le j) hj.le).2.trans_eq
      (by simp)
    obtain ⟨e3, hnn3⟩ := h.partial_le hm le_rfl
    rw [h.sum_eq] at e3
    apply cos_le_cos_of_mem hθj.le <;> (unfold sideAngle vertexAngle; linarith)

/-- The regular `n`-gon, `n ≥ 3`, has half central angles `π / n`. -/
theorem IsHalfCentralAngles.regular (n : ℕ) (hn : 2 < n) : IsHalfCentralAngles n
    (fun _ => π / n) where
  angle_pos := fun _ _ => by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact div_pos pi_pos this
  angle_lt := fun _ _ => by
    have : (2 : ℝ) < n := by exact_mod_cast hn
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith [pi_pos]
  sum_eq := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp [Finset.sum_const]; field_simp

/-- The `k`-th side line `x cos (sideAngle θ k) + y sin (sideAngle θ k) = cos (θ k)`
passes through the consecutive vertices with polar angles `vertexAngle θ k` and
`vertexAngle θ (k + 1)`. -/
theorem vertex_mem_side {θ : ℕ → ℝ} (k : ℕ) :
    Real.cos (vertexAngle θ k) * Real.cos (sideAngle θ k) +
        Real.sin (vertexAngle θ k) * Real.sin (sideAngle θ k) = Real.cos (θ k) ∧
      Real.cos (vertexAngle θ (k + 1)) * Real.cos (sideAngle θ k) +
        Real.sin (vertexAngle θ (k + 1)) * Real.sin (sideAngle θ k) = Real.cos (θ k) := by
  constructor
  · rw [← Real.cos_sub, show vertexAngle θ k - sideAngle θ k = -θ k by simp [sideAngle],
      Real.cos_neg]
  · have e : vertexAngle θ (k + 1) - sideAngle θ k = θ k := by
      rw [vertexAngle_succ]; simp [sideAngle]; ring
    rw [← Real.cos_sub, e]

/-- The sequence `θ₀, θ₁, θ₂, θ₂, …`. When `θ₀, θ₁, θ₂` are positive and add up to `π`, its first
three terms are the half central angles of the triangle inscribed in the unit circle with vertices
`1`, `circleMap 0 1 (2θ₀)` and `circleMap 0 1 (2θ₀ + 2θ₁)`; for other values they need not close a
triangle. -/
def triangleAngles (θ₀ θ₁ θ₂ : ℝ) : ℕ → ℝ :=
  fun k => if k = 0 then θ₀ else if k = 1 then θ₁ else θ₂

end InscribedPolygon

section InscribedTriangle

open Complex

private theorem exp_sub_exp_eq (a c : ℝ) :
    Complex.exp (a * Complex.I) - Complex.exp (c * Complex.I) =
      (2 * Real.sin ((a - c) / 2) : ℝ) * Complex.I *
        Complex.exp (((a + c) / 2 : ℝ) * Complex.I) := by
  push_cast
  set z : ℂ := ((a : ℂ) - c) / 2
  set F := Complex.exp ((((a : ℂ) + c) / 2) * Complex.I)
  have e1 : Complex.exp (-z * Complex.I) * F = Complex.exp (c * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; simp only [z]; ring
  have e2 : Complex.exp (z * Complex.I) * F = Complex.exp (a * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; simp only [z]; ring
  rw [Complex.sin, show (2 : ℂ) * ((Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) *
      Complex.I / 2) * Complex.I * F = (Complex.exp (-z * Complex.I) - Complex.exp
          (z * Complex.I)) *
      (Complex.I * Complex.I) * F by ring, Complex.I_mul_I, ← e1, ← e2]
  ring

private def expI (a : ℝ) : ℂ := Complex.exp (a * Complex.I)

private theorem expI_ratio {a b c : ℝ} (hb : Real.sin ((b - c) / 2) ≠ 0) :
    (expI a - expI c) / (expI b - expI c) =
      ((Real.sin ((a - c) / 2) / Real.sin ((b - c) / 2) : ℝ) : ℂ) *
        Complex.exp (((a - b) / 2 : ℝ) * Complex.I) := by
  unfold expI
  rw [exp_sub_exp_eq a c, exp_sub_exp_eq b c]
  have hE : Complex.exp (((b + c) / 2 : ℝ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hs : ((2 * Real.sin ((b - c) / 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero two_ne_zero hb
  have hexp : Complex.exp (((a + c) / 2 : ℝ) * Complex.I) =
      Complex.exp (((a - b) / 2 : ℝ) * Complex.I) * Complex.exp
          (((b + c) / 2 : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  have hb' : ((Real.sin ((b - c) / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hb
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  field_simp
  rw [Complex.ofReal_div]
  field_simp

private theorem angle_of_ratio {A B C : ℂ} {r x : ℝ} (hA : A ≠ C) (hB : B ≠ C) (hr : 0 < r)
    (hratio : (A - C) / (B - C) = (r : ℂ) * Complex.exp (x * Complex.I))
    (hx : x ∈ Set.Ioc (-π) π) : EuclideanGeometry.angle A C B = |x| := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
    Complex.angle_eq_abs_arg (sub_ne_zero.2 hA) (sub_ne_zero.2 hB), hratio,
    Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I, (toIocMod_eq_self _).2]
  simpa [show -π + 2 * π = π by ring] using hx

private theorem expI_ne {a c : ℝ} (h : Real.sin ((a - c) / 2) ≠ 0) : expI a ≠ expI c := by
  intro heq
  have := exp_sub_exp_eq a c
  unfold expI at heq
  rw [heq, sub_self] at this
  have h2 : ((2 * Real.sin ((a - c) / 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero two_ne_zero h
  exact (mul_ne_zero (mul_ne_zero h2 Complex.I_ne_zero) (Complex.exp_ne_zero _)) this.symm

private theorem angles_inscribed_triangle_aux {θ₀ θ₁ θ₂ : ℝ} (h0 : 0 < θ₀) (h1 : 0 < θ₁)
    (h2 : 0 < θ₂)
    (h0' : θ₀ < π / 2) (h1' : θ₁ < π / 2) (hs : θ₀ + θ₁ + θ₂ = π) :
    EuclideanGeometry.angle (expI 0) (expI (2 * θ₀ + 2 * θ₁)) (expI (2 * θ₀)) = θ₀ ∧
    EuclideanGeometry.angle (expI (2 * θ₀)) (expI 0) (expI (2 * θ₀ + 2 * θ₁)) = θ₁ ∧
    EuclideanGeometry.angle (expI (2 * θ₀ + 2 * θ₁)) (expI (2 * θ₀)) (expI 0) = θ₂ := by
  have hpi := pi_pos
  have sp : ∀ t,
      0 < t → t < π → 0 < Real.sin t := fun t ht ht' => Real.sin_pos_of_pos_of_lt_pi ht ht'
  refine ⟨?_, ?_, ?_⟩
  · -- the angle at the third vertex
    have hb : Real.sin ((2 * θ₀ - (2 * θ₀ + 2 * θ₁)) / 2) ≠ 0 := by
      rw [show (2 * θ₀ - (2 * θ₀ + 2 * θ₁)) / 2 = -θ₁ by ring, Real.sin_neg]
      exact neg_ne_zero.2 (sp _ h1 (by linarith)).ne'
    have ha : Real.sin ((0 - (2 * θ₀ + 2 * θ₁)) / 2) ≠ 0 := by
      rw [show (0 - (2 * θ₀ + 2 * θ₁)) / 2 = -(θ₀ + θ₁) by ring, Real.sin_neg]
      exact neg_ne_zero.2 (sp _ (by linarith) (by linarith)).ne'
    have hr : 0 < Real.sin ((0 - (2 * θ₀ + 2 * θ₁)) / 2) / Real.sin ((2 * θ₀ -
        (2 * θ₀ + 2 * θ₁)) / 2) := by
      rw [show (0 - (2 * θ₀ + 2 * θ₁)) / 2 = -(θ₀ + θ₁) by ring,
        show (2 * θ₀ - (2 * θ₀ + 2 * θ₁)) / 2 = -θ₁ by ring, Real.sin_neg, Real.sin_neg,
            neg_div_neg_eq]
      exact div_pos (sp _ (by linarith) (by linarith)) (sp _ h1 (by linarith))
    rw [angle_of_ratio (expI_ne ha) (expI_ne hb) hr (expI_ratio hb)]
    · rw [show (0 - 2 * θ₀) / 2 = -θ₀ by ring, abs_neg, abs_of_pos h0]
    · exact ⟨by linarith, by linarith⟩
  · -- the angle at the first vertex
    have hb : Real.sin ((2 * θ₀ + 2 * θ₁ - 0) / 2) ≠ 0 := by
      rw [show (2 * θ₀ + 2 * θ₁ - 0) / 2 = θ₀ + θ₁ by ring]
      exact (sp _ (by linarith) (by linarith)).ne'
    have ha : Real.sin ((2 * θ₀ - 0) / 2) ≠ 0 := by
      rw [show (2 * θ₀ - 0) / 2 = θ₀ by ring]; exact (sp _ h0 (by linarith)).ne'
    have hr : 0 < Real.sin ((2 * θ₀ - 0) / 2) / Real.sin ((2 * θ₀ + 2 * θ₁ - 0) / 2) := by
      rw [show (2 * θ₀ - 0) / 2 = θ₀ by ring, show (2 * θ₀ + 2 * θ₁ - 0) / 2 = θ₀ + θ₁ by ring]
      exact div_pos (sp _ h0 (by linarith)) (sp _ (by linarith) (by linarith))
    rw [angle_of_ratio (expI_ne ha) (expI_ne hb) hr (expI_ratio hb)]
    · rw [show (2 * θ₀ - (2 * θ₀ + 2 * θ₁)) / 2 = -θ₁ by ring, abs_neg, abs_of_pos h1]
    · exact ⟨by linarith, by linarith⟩
  · -- the angle at the second vertex
    have hb : Real.sin ((0 - 2 * θ₀) / 2) ≠ 0 := by
      rw [show (0 - 2 * θ₀) / 2 = -θ₀ by ring, Real.sin_neg]
      exact neg_ne_zero.2 (sp _ h0 (by linarith)).ne'
    have ha : Real.sin ((2 * θ₀ + 2 * θ₁ - 2 * θ₀) / 2) ≠ 0 := by
      rw [show (2 * θ₀ + 2 * θ₁ - 2 * θ₀) / 2 = θ₁ by ring]; exact (sp _ h1 (by linarith)).ne'
    set r := Real.sin ((2 * θ₀ + 2 * θ₁ - 2 * θ₀) / 2) / Real.sin ((0 - 2 * θ₀) / 2) with hrdef
    have hrneg : r < 0 := by
      rw [hrdef, show (2 * θ₀ + 2 * θ₁ - 2 * θ₀) / 2 = θ₁ by ring,
        show (0 - 2 * θ₀) / 2 = -θ₀ by ring, Real.sin_neg]
      exact div_neg_of_pos_of_neg (sp _ h1 (by linarith)) (neg_neg_of_pos (sp _ h0 (by linarith)))
    have hratio := expI_ratio (a := 2 * θ₀ + 2 * θ₁) (c := 2 * θ₀) hb
    rw [← hrdef] at hratio
    have hratio' : (expI (2 * θ₀ + 2 * θ₁) - expI (2 * θ₀)) / (expI 0 - expI (2 * θ₀)) =
        ((-r : ℝ) : ℂ) * Complex.exp (((-θ₂ : ℝ)) * Complex.I) := by
      rw [hratio, show (-θ₂ : ℝ) = (2 * θ₀ + 2 * θ₁ - 0) / 2 - π by linarith]
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
      field_simp
    rw [angle_of_ratio (expI_ne ha) (expI_ne hb) (by linarith) hratio']
    · rw [abs_neg, abs_of_pos h2]
    · exact ⟨by linarith, by linarith⟩

private theorem expI_eq_circleMap (a : ℝ) : expI a = circleMap 0 1 a := by
  simp [expI, circleMap]

/-- **Angles of a triangle inscribed in the unit circle.** For `θ₀, θ₁ ∈ (0, π/2)` and `θ₂ > 0` with
`θ₀ + θ₁ + θ₂ = π`, the triangle
with vertices `A = circleMap 0 1 0 = 1`, `B = circleMap 0 1 (2θ₀)` and
`C = circleMap 0 1 (2θ₀ + 2θ₁)` on the unit circle has angles `θ₀` at `C`, `θ₁` at `A` and `θ₂` at
`B`. -/
theorem angles_inscribed_triangle {θ₀ θ₁ θ₂ : ℝ} (h0 : 0 < θ₀) (h1 : 0 < θ₁) (h2 : 0 < θ₂)
    (h0' : θ₀ < π / 2) (h1' : θ₁ < π / 2) (hs : θ₀ + θ₁ + θ₂ = π) :
    EuclideanGeometry.angle (circleMap 0 1 0) (circleMap 0 1 (2 * θ₀ + 2 * θ₁))
        (circleMap 0 1 (2 * θ₀)) = θ₀ ∧
      EuclideanGeometry.angle (circleMap 0 1 (2 * θ₀)) (circleMap 0 1 0)
        (circleMap 0 1 (2 * θ₀ + 2 * θ₁)) = θ₁ ∧
      EuclideanGeometry.angle (circleMap 0 1 (2 * θ₀ + 2 * θ₁)) (circleMap 0 1 (2 * θ₀))
        (circleMap 0 1 0) = θ₂ := by
  simpa only [expI_eq_circleMap] using angles_inscribed_triangle_aux h0 h1 h2 h0' h1' hs

end InscribedTriangle

namespace UpperHalfSpace

open InscribedPolygon

/-! ### Cones over ideal polygons -/

private theorem volume_setOf_snd_fst_eq_zero :
    (volume : Measure (ℝ × ℝ × ℝ)) {p | p.2.1 = 0} = 0 := by
  have : {p : ℝ × ℝ × ℝ | p.2.1 = 0} = Set.univ ×ˢ ({0} ×ˢ Set.univ) := by ext p; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_singleton, zero_mul, mul_zero]

private def isoscelesRegion (θ : ℝ) : Set
    (ℝ × ℝ × ℝ) := orthoscheme θ θ ∪ reflect ⁻¹' orthoscheme θ θ

private theorem hyperbolicVolume_isoscelesRegion {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < π / 2) :
    hyperbolicVolume (isoscelesRegion θ) = ENNReal.ofReal (lobachevsky θ) := by
  have hS := measurableSet_orthoscheme θ θ
  have hR : MeasurableSet (reflect ⁻¹' orthoscheme θ θ) :=
    measurePreserving_reflect.measurable hS
  have hsub : orthoscheme θ θ ∩ reflect ⁻¹' orthoscheme θ θ ⊆ {p | p.2.1 = 0} := by
    rintro p ⟨⟨_, ⟨h1, _⟩, _⟩, ⟨_, ⟨h2, _⟩, _⟩⟩
    simp only [reflect] at h2
    simp only [Set.mem_ofPred_eq]; linarith
  have hnull : hyperbolicVolume (orthoscheme θ θ ∩ reflect ⁻¹' orthoscheme θ θ) = 0 :=
    measure_mono_null hsub (hyperbolicVolume_absolutelyContinuous volume_setOf_snd_fst_eq_zero)
  have h1 := hyperbolicVolume_orthoscheme_self hθ hθ2
  have h2 : hyperbolicVolume (reflect ⁻¹' orthoscheme θ θ) =
      ENNReal.ofReal (lobachevsky θ / 2) := by
    rw [measurePreserving_reflect_hyperbolicVolume.measure_preimage hS.nullMeasurableSet, h1]
  have hu := measure_union_add_inter (μ := hyperbolicVolume) (orthoscheme θ θ) hR
  rw [hnull, add_zero] at hu
  unfold isoscelesRegion
  rw [hu, h1, h2]
  rcases le_or_gt 0 (lobachevsky θ / 2) with h | h
  · rw [← ENNReal.ofReal_add h h]; ring_nf
  · rw [ENNReal.ofReal_of_nonpos h.le, ENNReal.ofReal_of_nonpos (by linarith)]; simp

private def horizontalPart (p : ℝ × ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2.1 : ℂ) * Complex.I

private def polarAngle (p : ℝ × ℝ × ℝ) : ℝ :=
  toIcoMod Real.two_pi_pos 0 (Complex.arg (horizontalPart p))

private theorem eq_norm_mul_polarAngle (p : ℝ × ℝ × ℝ) :
    p.1 = ‖horizontalPart p‖ * Real.cos (polarAngle p) ∧ p.2.1 = ‖horizontalPart p‖ * Real.sin
        (polarAngle p) := by
  have hsub := toIcoMod_sub_self Real.two_pi_pos 0 (Complex.arg (horizontalPart p))
  have hβ : polarAngle p = Complex.arg (horizontalPart p) +
      ((-toIcoDiv Real.two_pi_pos 0 (Complex.arg (horizontalPart p)) : ℤ) : ℝ) * (2 * π) := by
    unfold polarAngle; rw [zsmul_eq_mul] at hsub; push_cast at hsub ⊢; linarith
  rw [hβ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
    Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  simp [horizontalPart]

private theorem polarAngle_mem (p : ℝ × ℝ × ℝ) : polarAngle p ∈ Set.Ico 0 (2 * π) := by
  have := toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg (horizontalPart p))
  simpa [polarAngle] using this

private theorem measurable_polarAngle : Measurable polarAngle := by
  have hw : Measurable horizontalPart := by unfold horizontalPart; fun_prop
  have ha : Measurable fun p => Complex.arg (horizontalPart p) := Complex.measurable_arg.comp hw
  have : polarAngle = fun p => Complex.arg (horizontalPart p) -
      (⌊(Complex.arg (horizontalPart p) - 0) / (2 * π)⌋ : ℤ) • (2 * π) := by
    funext p; unfold polarAngle toIcoMod; rw [toIcoDiv_eq_floor]
  rw [this]
  refine ha.sub (Measurable.smul_const ?_ _)
  exact (Int.measurable_floor.comp ((ha.sub_const 0).div_const _))

/-- The cone to `∞` over the ideal polygon with half central angles `θ`: the points of the upper
half-space above the unit hemisphere whose projection to the plane `z = 0` satisfies the `n` side
inequalities `x cos (sideAngle θ k) + y sin (sideAngle θ k) ≤ cos (θ k)`. -/
def idealPolygonCone (n : ℕ) (θ : ℕ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | (∀ k < n,
      p.1 * Real.cos (sideAngle θ k) + p.2.1 * Real.sin (sideAngle θ k) ≤ Real.cos (θ k)) ∧
    √(1 - p.1 ^ 2 - p.2.1 ^ 2) < p.2.2}

private def polygonPiece (θ : ℕ → ℝ) (k : ℕ) : Set (ℝ × ℝ × ℝ) := rotate
    (-sideAngle θ k) ⁻¹' isoscelesRegion (θ k)

private def polygonSector (θ : ℕ → ℝ) (k : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {p | polarAngle p ∈ Set.Ico (vertexAngle θ k) (vertexAngle θ (k + 1))}

private theorem mem_isoscelesRegion {θ : ℝ} {q : ℝ × ℝ × ℝ} :
    q ∈ isoscelesRegion θ ↔ (0 ≤ q.1 ∧ q.1 ≤ Real.cos θ) ∧ |q.2.1| ≤ q.1 * Real.tan θ ∧
      √(1 - q.1 ^ 2 - q.2.1 ^ 2) < q.2.2 := by
  simp only [isoscelesRegion, orthoscheme, reflect, Set.mem_union, Set.mem_preimage,
      Set.mem_ofPred_eq,
    Set.mem_Icc, Set.mem_Ioi, neg_sq]
  constructor
  · rintro (⟨h1, ⟨h2, h3⟩, h4⟩ | ⟨h1, ⟨h2, h3⟩, h4⟩)
    · exact ⟨h1, by rw [abs_of_nonneg h2]; exact h3, h4⟩
    · exact ⟨h1, by rw [abs_of_nonpos (by linarith)]; exact h3, h4⟩
  · rintro ⟨h1, h2, h4⟩
    rcases le_total 0 q.2.1 with h | h
    · left; exact ⟨h1, ⟨h, by rw [abs_of_nonneg h] at h2; exact h2⟩, h4⟩
    · right; exact ⟨h1, ⟨by linarith, by rw [abs_of_nonpos h] at h2; exact h2⟩, h4⟩

private theorem rotate_neg_apply (φ : ℝ) (p : ℝ × ℝ × ℝ) :
    rotate (-φ) p = (p.1 * Real.cos φ + p.2.1 * Real.sin φ,
      -(p.1 * Real.sin φ) + p.2.1 * Real.cos φ, p.2.2) := by
  simp [rotate, Real.cos_neg, Real.sin_neg]

private theorem
    _root_.MathlibExt.Hyperbolic.InscribedPolygon.IsHalfCentralAngles.piece_subset_cone
    {n : ℕ} {θ : ℕ → ℝ}
    (h : IsHalfCentralAngles n θ)
    {k : ℕ} (hk : k < n) :
    polygonPiece θ k ⊆ idealPolygonCone n θ := by
  intro p hp
  simp only [polygonPiece, Set.mem_preimage, rotate_neg_apply] at hp
  rw [mem_isoscelesRegion] at hp
  obtain ⟨⟨hx0, hx1⟩, hy, hz⟩ := hp
  set φ := sideAngle θ k
  set x := p.1 * Real.cos φ + p.2.1 * Real.sin φ with hxdef
  set y := -(p.1 * Real.sin φ) + p.2.1 * Real.cos φ with hydef
  have pyth := Real.sin_sq_add_cos_sq φ
  have hp1 : p.1 = x * Real.cos φ - y * Real.sin φ := by
    simp only [x, y]; linear_combination (-p.1) * pyth
  have hp2 : p.2.1 = x * Real.sin φ + y * Real.cos φ := by
    simp only [x, y]; linear_combination (-p.2.1) * pyth
  have hθ := h.angle_pos k hk
  have hθ' := h.angle_lt k hk
  have hc : 0 < Real.cos (θ k) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ'⟩
  have hs : 0 < Real.sin (θ k) := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [pi_pos])
  have hy' : |y| / Real.sin (θ k) ≤ x / Real.cos (θ k) := by
    rw [div_le_div_iff₀ hs hc]
    have := hy; rw [Real.tan_eq_sin_div_cos, mul_div_assoc'] at this
    rw [le_div_iff₀ hc] at this; linarith
  refine ⟨fun j hj => ?_, ?_⟩
  · set D := φ - sideAngle θ j
    set s := (x / Real.cos (θ k) - y / Real.sin (θ k)) / 2
    set t := (x / Real.cos (θ k) + y / Real.sin (θ k)) / 2
    have hs0 : 0 ≤ s := by
      have := le_abs_self y; have := div_le_div_of_nonneg_right this hs.le; simp only [s]; linarith
    have ht0 : 0 ≤ t := by
      have := neg_abs_le y; have := div_le_div_of_nonneg_right this hs.le
      simp only [t]; rw [neg_div] at this; linarith
    have hst : s + t ≤ 1 := by
      have : s + t = x / Real.cos (θ k) := by simp only [s, t]; ring
      rw [this]; exact (div_le_one hc).2 hx1
    have hA := h.vertex_cos_le hk.le hj
    have hB := h.vertex_cos_le (Nat.succ_le_of_lt hk) hj
    have hcj : 0 ≤ Real.cos (θ j) :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [h.angle_pos j hj], h.angle_lt j hj⟩).le
    have hvk : vertexAngle θ k - sideAngle θ j = D - θ k := by simp only [D, φ, sideAngle]; ring
    have hvk1 : vertexAngle θ k.succ - sideAngle θ j = D + θ k := by
      simp only [D, φ, sideAngle]; rw [vertexAngle_succ]; ring
    rw [hvk] at hA; rw [hvk1] at hB
    have key : p.1 * Real.cos (sideAngle θ j) + p.2.1 * Real.sin (sideAngle θ j) =
        s * Real.cos (D - θ k) + t * Real.cos (D + θ k) := by
      rw [hp1, hp2, Real.cos_sub, Real.cos_add]
      simp only [s, t, D, Real.cos_sub, Real.sin_sub]
      field_simp
      ring
    rw [key]
    nlinarith [mul_le_mul_of_nonneg_left hA hs0, mul_le_mul_of_nonneg_left hB ht0]
  · have : p.1 ^ 2 + p.2.1 ^ 2 = x ^ 2 + y ^ 2 := by
      rw [hp1, hp2]; linear_combination (x ^ 2 + y ^ 2) * pyth
    rw [show 1 - p.1 ^ 2 - p.2.1 ^ 2 = 1 - x ^ 2 - y ^ 2 by linarith]
    exact hz

private theorem sin_abs_le {θ δ : ℝ} (hθ : θ < π / 2) (hδ : |δ| ≤ θ) :
    |Real.sin δ| * Real.cos θ ≤ Real.cos δ * Real.sin θ := by
  have hpi := pi_pos
  have h0 : 0 ≤ |δ| := abs_nonneg δ
  have hsabs : |Real.sin δ| = Real.sin |δ| := by
    rcases le_total 0 δ with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by
        rw [abs_of_nonneg h] at hδ; linarith))]
    · rw [abs_of_nonpos h, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by
        rw [abs_of_nonpos h] at hδ; linarith)), Real.sin_neg]
  have hcabs : Real.cos δ = Real.cos |δ| := (Real.cos_abs δ).symm
  rw [hsabs, hcabs]
  have := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hδ) (by linarith)
  rw [Real.sin_sub] at this
  linarith

private theorem
    _root_.MathlibExt.Hyperbolic.InscribedPolygon.IsHalfCentralAngles.cone_inter_sector_subset_piece
    {n : ℕ}
    {θ : ℕ → ℝ}
    (h : IsHalfCentralAngles n θ) {k : ℕ}
    (hk : k < n) : idealPolygonCone n θ ∩ polygonSector θ k ⊆ polygonPiece θ k := by
  rintro p ⟨⟨hcon, hz⟩, hsec⟩
  obtain ⟨hp1, hp2⟩ := eq_norm_mul_polarAngle p
  set r := ‖horizontalPart p‖
  set β := polarAngle p
  have hr : 0 ≤ r := norm_nonneg _
  simp only [polygonSector, Set.mem_ofPred_eq, Set.mem_Ico] at hsec
  rw [vertexAngle_succ] at hsec
  set δ := β - sideAngle θ k with hδ
  have hθ := h.angle_pos k hk
  have hθ' := h.angle_lt k hk
  have hδabs : |δ| ≤ θ k := by rw [abs_le]; constructor <;> (simp only [δ, sideAngle]; linarith)
  have hcδ : 0 ≤ Real.cos δ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.1 hδabs).1],
    by linarith [(abs_le.1 hδabs).2]⟩
  have hc : 0 < Real.cos (θ k) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ'⟩
  have hx : p.1 * Real.cos (sideAngle θ k) + p.2.1 * Real.sin (sideAngle θ k) = r * Real.cos δ := by
    rw [hp1, hp2, hδ, Real.cos_sub]; ring
  have hy : -(p.1 * Real.sin (sideAngle θ k)) + p.2.1 * Real.cos
      (sideAngle θ k) = r * Real.sin δ := by
    rw [hp1, hp2, hδ, Real.sin_sub]; ring
  simp only [polygonPiece, Set.mem_preimage, rotate_neg_apply, mem_isoscelesRegion]
  rw [hx, hy]
  refine ⟨⟨mul_nonneg hr hcδ, ?_⟩, ?_, ?_⟩
  · rw [← hx]; exact hcon k hk
  · rw [abs_mul, abs_of_nonneg hr, Real.tan_eq_sin_div_cos, mul_assoc, mul_div_assoc']
    apply mul_le_mul_of_nonneg_left _ hr
    rw [le_div_iff₀ hc]
    exact sin_abs_le hθ' hδabs
  · have : (r * Real.cos δ) ^ 2 + (r * Real.sin δ) ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 := by
      rw [hp1, hp2]; have := Real.sin_sq_add_cos_sq δ; have := Real.sin_sq_add_cos_sq β
      nlinarith
    rw [show 1 - (r * Real.cos δ) ^ 2 - (r * Real.sin δ) ^ 2 = 1 - p.1 ^ 2 - p.2.1 ^ 2 by
      linarith]
    exact hz

private theorem abs_le_of_cone_condition {θ δ : ℝ} (hθ : 0 < θ)
    (hs : |Real.sin δ| * Real.cos θ ≤ Real.cos δ * Real.sin θ) :
    ∃ m : ℤ, δ = toIocMod Real.two_pi_pos (-π) δ + m * (2 * π) ∧
      |toIocMod Real.two_pi_pos (-π) δ| ≤ θ := by
  have hpi := pi_pos
  set δ1 := toIocMod Real.two_pi_pos (-π) δ with hδ1
  have hmem := toIocMod_mem_Ioc Real.two_pi_pos (-π) δ
  rw [← hδ1] at hmem
  have hsub := toIocMod_sub_self Real.two_pi_pos (-π) δ
  rw [← hδ1, zsmul_eq_mul] at hsub
  refine ⟨toIocDiv Real.two_pi_pos (-π) δ, by push_cast at hsub; linarith, ?_⟩
  have hδeq : δ = δ1 + (toIocDiv Real.two_pi_pos (-π) δ : ℤ) * (2 * π) := by
    push_cast at hsub; linarith
  have hc1 : Real.cos δ = Real.cos δ1 := by rw [hδeq, Real.cos_add_int_mul_two_pi]
  have hs1 : Real.sin δ = Real.sin δ1 := by rw [hδeq, Real.sin_add_int_mul_two_pi]
  rw [hc1, hs1] at hs
  have hsabs : |Real.sin δ1| = Real.sin |δ1| := by
    rcases le_total 0 δ1 with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by
        linarith [hmem.2]))]
    · rw [abs_of_nonpos h, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by
        linarith [hmem.1])), Real.sin_neg]
  rw [hsabs, ← Real.cos_abs δ1] at hs
  by_contra hlt
  push Not at hlt
  have habs_le : |δ1| ≤ π := abs_le.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hneg : Real.sin (θ - |δ1|) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  rw [Real.sin_sub] at hneg
  linarith

private theorem
    _root_.MathlibExt.Hyperbolic.InscribedPolygon.IsHalfCentralAngles.piece_diff_subset
    {n : ℕ} {θ : ℕ → ℝ}
    (h : IsHalfCentralAngles n θ)
    {k : ℕ} (hk : k < n)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ polygonPiece θ k)
    (hne : -(p.1 * Real.sin (vertexAngle θ (k + 1))) + p.2.1 * Real.cos (vertexAngle θ
        (k + 1)) ≠ 0) :
    p ∈ polygonSector θ k := by
  have hpi := pi_pos
  obtain ⟨hp1, hp2⟩ := eq_norm_mul_polarAngle p
  set r := ‖horizontalPart p‖
  set β := polarAngle p
  have hβ := polarAngle_mem p
  have hθ := h.angle_pos k hk
  have hθ' := h.angle_lt k hk
  set a := vertexAngle θ (k + 1)
  have hne' : r * Real.sin (β - a) ≠ 0 := by
    rw [Real.sin_sub]; intro h0; apply hne; rw [hp1, hp2]; linarith
  have hr : 0 < r := lt_of_le_of_ne (norm_nonneg _) (fun h0 => hne' (by rw [← h0, zero_mul]))
  simp only [polygonPiece, Set.mem_preimage, rotate_neg_apply, mem_isoscelesRegion] at hp
  obtain ⟨⟨hx0, -⟩, hy, -⟩ := hp
  set φ := sideAngle θ k
  set δ := β - φ with hδ
  have hx : p.1 * Real.cos φ + p.2.1 * Real.sin φ = r * Real.cos δ := by
    rw [hp1, hp2, hδ, Real.cos_sub]; ring
  have hy' : -(p.1 * Real.sin φ) + p.2.1 * Real.cos φ = r * Real.sin δ := by
    rw [hp1, hp2, hδ, Real.sin_sub]; ring
  rw [hx] at hx0; rw [hx, hy'] at hy
  have hcδ : 0 ≤ Real.cos δ := (mul_nonneg_iff_of_pos_left hr).1 hx0
  have hc : 0 < Real.cos (θ k) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ'⟩
  have hsc : |Real.sin δ| * Real.cos (θ k) ≤ Real.cos δ * Real.sin (θ k) := by
    rw [abs_mul, abs_of_pos hr, Real.tan_eq_sin_div_cos, mul_assoc, mul_div_assoc'] at hy
    have := (mul_le_mul_iff_of_pos_left hr).1 hy
    rwa [le_div_iff₀ hc] at this
  obtain ⟨m, hm, hδ1⟩ := abs_le_of_cone_condition hθ hsc
  set δ1 := toIocMod Real.two_pi_pos (-π) δ
  have hvk : 0 ≤ vertexAngle θ k := by
    rw [← vertexAngle_zero θ]; exact h.vertexAngle_mono (Nat.zero_le _) hk.le
  have hvk1 : vertexAngle θ (k + 1) ≤ 2 * π := by
    rw [← h.vertexAngle_n]; exact h.vertexAngle_mono hk (le_refl _)
  have hsucc := vertexAngle_succ θ k
  have hφ : φ = vertexAngle θ k + θ k := rfl
  obtain ⟨hβ0, hβ1⟩ := hβ
  have hδlo : -φ ≤ δ := by rw [hδ]; linarith
  have hδhi : δ < 2 * π - φ := by rw [hδ]; linarith
  have h1 := (abs_le.1 hδ1).1
  have h2 := (abs_le.1 hδ1).2
  have hm_le : m ≤ 0 := by
    by_contra hm0; push Not at hm0
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    nlinarith
  have hm_ge : 0 ≤ m ∨ (δ = -φ ∧ φ = 2 * π - θ k) := by
    by_cases hm0 : 0 ≤ m
    · exact Or.inl hm0
    · right; push Not at hm0
      have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
      constructor <;> nlinarith
  simp only [polygonSector, Set.mem_ofPred_eq, Set.mem_Ico]
  rcases hm_ge with hm0 | ⟨hd, hφe⟩
  · have hm00 : m = 0 := le_antisymm hm_le hm0
    rw [hm00] at hm; simp only [Int.cast_zero, zero_mul, add_zero] at hm
    refine ⟨by rw [hδ] at hm; linarith, lt_of_le_of_ne (by rw [hδ] at hm; linarith) ?_⟩
    intro heq
    apply hne'
    rw [show β - a = 0 by simp only [a]; rw [← heq]; ring, Real.sin_zero, mul_zero]
  · exfalso
    apply hne'
    have hβ0' : β = 0 := by rw [hδ] at hd; linarith
    have ha : a = 2 * π := by simp only [a]; rw [hsucc]; linarith
    rw [hβ0', ha, zero_sub, Real.sin_neg, Real.sin_two_pi, neg_zero, mul_zero]

private theorem
    _root_.MathlibExt.Hyperbolic.InscribedPolygon.IsHalfCentralAngles.exists_sector
    {n : ℕ} {θ : ℕ → ℝ}
    (h : IsHalfCentralAngles n θ)
    (p : ℝ × ℝ × ℝ) :
    ∃ k < n, p ∈ polygonSector θ k := by
  have hβ := polarAngle_mem p
  have hex : ∃ k, polarAngle p < vertexAngle θ (k + 1) ∨ n ≤ k :=
    ⟨n - 1, Or.inl (by rw [Nat.sub_add_cancel h.pos, h.vertexAngle_n]; exact hβ.2)⟩
  classical
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  have hkmin : ∀ j < k, ¬ (polarAngle p < vertexAngle θ
      (j + 1) ∨ n ≤ j) := fun j hj => Nat.find_min hex hj
  have hkn : k < n := by
    by_contra hkn; push Not at hkn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact absurd h.pos (by omega)
    · have := hkmin (n - 1) (by omega)
      push Not at this
      have h2 := this.1
      rw [Nat.sub_add_cancel hpos, h.vertexAngle_n] at h2
      linarith [hβ.2]
  have hlt : polarAngle p < vertexAngle θ (k + 1) := hk.resolve_right (by omega)
  refine ⟨k, hkn, ?_, hlt⟩
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · rw [h0, vertexAngle_zero]; exact hβ.1
  · have := hkmin (k - 1) (by omega)
    push Not at this
    rw [Nat.sub_add_cancel hpos] at this
    exact this.1

private theorem
    _root_.MathlibExt.Hyperbolic.InscribedPolygon.IsHalfCentralAngles.sector_disjoint
    {n : ℕ} {θ : ℕ → ℝ}
    (h : IsHalfCentralAngles n θ)
    {j k : ℕ} (hj : j < n)
    (hk : k < n) (hjk : j ≠ k) : Disjoint (polygonSector θ j) (polygonSector θ k) := by
  rw [Set.disjoint_left]
  intro p hpj hpk
  simp only [polygonSector, Set.mem_ofPred_eq, Set.mem_Ico] at hpj hpk
  rcases Nat.lt_or_gt_of_ne hjk with hlt | hlt
  · have := h.vertexAngle_mono (Nat.succ_le_of_lt hlt) hk.le; linarith [hpj.2, hpk.1]
  · have := h.vertexAngle_mono (Nat.succ_le_of_lt hlt) hj.le; linarith [hpk.2, hpj.1]

private theorem measurableSet_isoscelesRegion (θ : ℝ) : MeasurableSet (isoscelesRegion θ) :=
  (measurableSet_orthoscheme θ θ).union (measurePreserving_reflect.measurable
      (measurableSet_orthoscheme θ θ))

private theorem measurableSet_polygonPiece (θ : ℕ → ℝ) (k : ℕ) : MeasurableSet (polygonPiece θ k) :=
  (measurePreserving_rotate _).measurable (measurableSet_isoscelesRegion _)

private theorem measurableSet_polygonSector (θ : ℕ → ℝ) (k : ℕ) : MeasurableSet
    (polygonSector θ k) :=
  measurable_polarAngle measurableSet_Ico

/-- The cone `idealPolygonCone n θ` is measurable. -/
theorem measurableSet_idealPolygonCone (n : ℕ) (θ : ℕ → ℝ) : MeasurableSet
    (idealPolygonCone n θ) := by
  have e : idealPolygonCone n θ = (⋂ k ∈ Finset.range n, {p : ℝ × ℝ × ℝ |
      p.1 * Real.cos (sideAngle θ k) + p.2.1 * Real.sin (sideAngle θ k) ≤ Real.cos (θ k)}) ∩
      {p | √(1 - p.1 ^ 2 - p.2.1 ^ 2) < p.2.2} := by
    ext p; simp [idealPolygonCone]
  rw [e]
  refine MeasurableSet.inter (Finset.measurableSet_biInter _ fun k _ => ?_)
    (measurableSet_lt (by fun_prop) measurable_snd.snd)
  exact measurableSet_le (by fun_prop) measurable_const

private theorem volume_setOf_rotated_plane (a : ℝ) :
    (volume : Measure (ℝ × ℝ × ℝ)) {p | -(p.1 * Real.sin a) + p.2.1 * Real.cos a = 0} = 0 := by
  have e : {p : ℝ × ℝ × ℝ | -(p.1 * Real.sin a) + p.2.1 * Real.cos a = 0} =
      rotate (-a) ⁻¹' {q | q.2.1 = 0} := by
    ext p; simp [rotate_neg_apply]
  have hmeas : MeasurableSet {q : ℝ × ℝ × ℝ | q.2.1 = 0} :=
    measurableSet_eq_fun measurable_snd.fst measurable_const
  rw [e, (measurePreserving_rotate (-a)).measure_preimage hmeas.nullMeasurableSet,
    volume_setOf_snd_fst_eq_zero]

private theorem hyperbolicVolume_idealPolygonCone_sum {n : ℕ} {θ : ℕ → ℝ}
    (h : IsHalfCentralAngles n θ) :
    hyperbolicVolume (idealPolygonCone n θ) =
      ∑ k ∈ Finset.range n, ENNReal.ofReal (lobachevsky (θ k)) := by
  have hcone := measurableSet_idealPolygonCone n θ
  have hunion : idealPolygonCone n θ = ⋃ k ∈ Finset.range n,
      (idealPolygonCone n θ ∩ polygonSector θ k) := by
    ext p; constructor
    · intro hp
      obtain ⟨k, hk, hks⟩ := h.exists_sector p
      exact Set.mem_biUnion (Finset.mem_range.2 hk) ⟨hp, hks⟩
    · intro hp
      obtain ⟨k, -, hk⟩ := Set.mem_iUnion₂.1 hp
      exact hk.1
  have hdisj : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun k => idealPolygonCone n θ ∩ polygonSector θ k) := by
    intro j hj k hk hjk
    exact ((h.sector_disjoint (Finset.mem_range.1 hj) (Finset.mem_range.1 hk) hjk).mono
      Set.inter_subset_right Set.inter_subset_right)
  rw [hunion,
    measure_biUnion_finset hdisj (fun k _ => hcone.inter (measurableSet_polygonSector θ k))]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  have hpiece : hyperbolicVolume (polygonPiece θ k) = ENNReal.ofReal (lobachevsky (θ k)) := by
    rw [polygonPiece, (measurePreserving_rotate_hyperbolicVolume _).measure_preimage
      (measurableSet_isoscelesRegion _).nullMeasurableSet,
      hyperbolicVolume_isoscelesRegion (h.angle_pos k hk') (h.angle_lt k hk')]
  rw [← hpiece]
  apply le_antisymm
  · exact measure_mono (h.cone_inter_sector_subset_piece hk')
  · set N := {p : ℝ × ℝ × ℝ | -(p.1 * Real.sin (vertexAngle θ (k + 1))) + p.2.1 * Real.cos
      (vertexAngle θ (k + 1)) = 0}
    have hN : hyperbolicVolume N = 0 := hyperbolicVolume_absolutelyContinuous
        (volume_setOf_rotated_plane _)
    have hsub : polygonPiece θ k ⊆ (idealPolygonCone n θ ∩ polygonSector θ k) ∪ N := by
      intro p hp
      by_cases hpN : p ∈ N
      · exact Or.inr hpN
      · exact Or.inl ⟨h.piece_subset_cone hk' hp, h.piece_diff_subset hk' hp hpN⟩
    calc hyperbolicVolume (polygonPiece θ k)
        ≤ hyperbolicVolume ((idealPolygonCone n θ ∩ polygonSector θ k) ∪ N) := measure_mono hsub
      _ ≤ hyperbolicVolume (idealPolygonCone n θ ∩ polygonSector θ k) + hyperbolicVolume N :=
          measure_union_le _ _
      _ = hyperbolicVolume (idealPolygonCone n θ ∩ polygonSector θ k) := by rw [hN, add_zero]

/-- **The volume of the cone over an ideal polygon.** Let `θ 0, …, θ (n - 1)` be the half central
angles of a convex polygon inscribed in the unit circle and containing the origin
(`InscribedPolygon.IsHalfCentralAngles n θ`). Then the cone to `∞` over the corresponding ideal
polygon on the unit hemisphere has hyperbolic volume `∑_{k<n} Л(θ k)`, where `Л` is the
Lobachevsky function. -/
theorem hyperbolicVolume_idealPolygonCone {n : ℕ} {θ : ℕ → ℝ} (h : IsHalfCentralAngles n θ) :
    hyperbolicVolume (idealPolygonCone n θ) =
      ENNReal.ofReal (∑ k ∈ Finset.range n, lobachevsky (θ k)) := by
  rw [hyperbolicVolume_idealPolygonCone_sum h, ENNReal.ofReal_sum_of_nonneg]
  intro k hk
  have hk' := Finset.mem_range.1 hk
  exact lobachevsky_nonneg (h.angle_pos k hk').le (h.angle_lt k hk').le

/-- The cone to `∞` over the regular ideal `n`-gon, `n ≥ 3`, has hyperbolic volume `n Л(π/n)`,
where `Л` is the Lobachevsky function. For `n = 3` this is the regular ideal tetrahedron, of volume
`3 Л(π/3)`. -/
theorem hyperbolicVolume_regular_idealPolygonCone (n : ℕ) (hn : 2 < n) :
    hyperbolicVolume (idealPolygonCone n fun _ ↦ π / n) =
      ENNReal.ofReal (n * lobachevsky (π / n)) := by
  rw [hyperbolicVolume_idealPolygonCone (IsHalfCentralAngles.regular n hn)]
  simp

/-- **The volume of an ideal tetrahedron over an acute triangle.** Let `θ₀, θ₁, θ₂ ∈ (0, π/2)`
with `θ₀ + θ₁ + θ₂ = π`, and let `A = 1`, `B = circleMap 0 1 (2θ₀)`, `C = circleMap 0 1 (2θ₀ + 2θ₁)`
be the vertices, in counterclockwise order, of the acute triangle inscribed in the unit circle with
these half central angles. The ideal tetrahedron with vertices `∞, A, B, C`, in normal position
(the cone `idealPolygonCone 3 (triangleAngles θ₀ θ₁ θ₂)`), has hyperbolic volume
`Л(∠BAC) + Л(∠CBA) + Л(∠ACB)`, the sum of the Lobachevsky function `Л` over the Euclidean angles
of the triangle `ABC`. -/
theorem hyperbolicVolume_idealTetrahedron_of_acute {θ₀ θ₁ θ₂ : ℝ} (h0 : 0 < θ₀) (h1 : 0 < θ₁)
    (h2 : 0 < θ₂) (h0' : θ₀ < π / 2) (h1' : θ₁ < π / 2) (h2' : θ₂ < π / 2)
    (hs : θ₀ + θ₁ + θ₂ = π) :
    hyperbolicVolume (idealPolygonCone 3 (triangleAngles θ₀ θ₁ θ₂)) = ENNReal.ofReal
      (lobachevsky (EuclideanGeometry.angle (circleMap 0 1 (2 * θ₀)) (circleMap 0 1 0)
          (circleMap 0 1 (2 * θ₀ + 2 * θ₁))) +
        lobachevsky (EuclideanGeometry.angle (circleMap 0 1 (2 * θ₀ + 2 * θ₁))
          (circleMap 0 1 (2 * θ₀)) (circleMap 0 1 0)) +
        lobachevsky (EuclideanGeometry.angle (circleMap 0 1 0)
          (circleMap 0 1 (2 * θ₀ + 2 * θ₁)) (circleMap 0 1 (2 * θ₀)))) := by
  have hF : IsHalfCentralAngles 3 (triangleAngles θ₀ θ₁ θ₂) :=
    ⟨fun k hk => by interval_cases k; exacts [h0, h1, h2],
      fun k hk => by interval_cases k; exacts [h0', h1', h2'],
      by simp [Finset.sum_range_succ, triangleAngles]; linarith⟩
  obtain ⟨a0, a1, a2⟩ := angles_inscribed_triangle h0 h1 h2 h0' h1' hs
  rw [hyperbolicVolume_idealPolygonCone hF, a0, a1, a2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, triangleAngles]
  norm_num
  congr 1; ring

end UpperHalfSpace

end MathlibExt.Hyperbolic

end
