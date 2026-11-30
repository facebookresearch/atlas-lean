/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Lobachevsky
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The signed Lobachevsky triangle function

For three points `a, b, c` of `ℂ`, `Complex.lobachevskyTriangle a b c` is
`Л(arg ((c - a)/(b - a))) + Л(arg ((a - b)/(c - b))) + Л(arg ((b - c)/(a - c)))`, where `Л` is the
Lobachevsky function (`Real.lobachevsky`). For a counterclockwise triangle the three arguments are
its angles, so this is `Л(α) + Л(β) + Л(γ)`, the volume of the ideal tetrahedron in hyperbolic
`3`-space with vertices `∞, a, b, c` (upper half-space model); the function is alternating in its
arguments, so it extends that volume to a signed volume. No volume is defined here.

## Main results

* `Complex.lobachevskyTriangle_cyclic`, `Complex.lobachevskyTriangle_swap`: invariance under cyclic
  relabelling and a sign change under a transposition.
* `Complex.lobachevskyTriangle_similarity`, `Complex.lobachevskyTriangle_conj`: invariance under
  similarities `x ↦ α x + β`, `α ≠ 0`, and a sign change under complex conjugation.
* `Complex.lobachevskyTriangle_eq_zero_of_twiceSignedArea_eq_zero`: it vanishes on collinear
  points (`Complex.twiceSignedArea` is twice the signed area; see
  `Complex.twiceSignedArea_eq_areaForm`).
* `Complex.lobachevskyTriangle_eq_of_isCCW`: for a counterclockwise triangle it is the sum of `Л`
  over the Euclidean angles.
* `Complex.hasDerivAt_lobachevskyTriangle` and `Complex.continuousAt_lobachevskyTriangle`: its
  derivative along a curve in the third vertex, and its continuity there.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 3rd ed., Graduate Texts in Mathematics
  149, Springer, 2019, §§10.4–10.5 (vertex invariants of triangles and volumes of ideal tetrahedra).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public noncomputable section

open Real
open scoped EuclideanGeometry Topology

namespace Complex

/-- The ratio `(w - u) / (v - u)` attached to the vertex `u` of the triangle `(u, v, w)` in `ℂ`. Its
argument is the angle of the triangle at `u`, measured from `v - u` to `w - u`. -/
def vertexRatio (u v w : ℂ) : ℂ := (w - u) / (v - u)

/-- Twice the signed area `Re (v - u) Im (w - u) - Im (v - u) Re (w - u)` of the triangle
`(u, v, w)` in `ℂ`: positive when the vertices are listed counterclockwise, zero exactly when they
are collinear. -/
def twiceSignedArea (u v w : ℂ) : ℝ := (v - u).re * (w - u).im - (v - u).im * (w - u).re

/-- The triangle `(u, v, w)` in `ℂ` is nondegenerate with counterclockwise vertices: its signed
area, `Complex.orientation.areaForm (v - u) (w - u) / 2` (`Complex.twiceSignedArea_eq_areaForm`), is
positive. -/
def IsCCW (u v w : ℂ) : Prop := 0 < twiceSignedArea u v w

attribute [local instance] Complex.finrank_real_complex_fact in
/-- `twiceSignedArea u v w` is Mathlib's area form of `ℂ` with its standard orientation, evaluated
on `v - u` and `w - u`. -/
theorem twiceSignedArea_eq_areaForm (u v w : ℂ) :
    twiceSignedArea u v w = Complex.orientation.areaForm (v - u) (w - u) := by
  rw [Complex.areaForm]
  simp [twiceSignedArea]
  ring

/-- The signed area is invariant under cyclic relabelling of the vertices. -/
theorem twiceSignedArea_cyclic (u v w : ℂ) : twiceSignedArea v w u = twiceSignedArea u v w := by
  simp only [twiceSignedArea, sub_re, sub_im]; ring

/-- Counterclockwise orientation is invariant under cyclic relabelling of the vertices. -/
theorem IsCCW.cyclic {u v w : ℂ} (h : IsCCW u v w) : IsCCW v w u := by
  unfold IsCCW at *; rwa [twiceSignedArea_cyclic]

/-- The first two vertices of a counterclockwise triangle are distinct. -/
theorem IsCCW.ne {u v w : ℂ} (h : IsCCW u v w) : v ≠ u := by
  rintro rfl; simp [IsCCW, twiceSignedArea] at h

/-- `Im ((w - u) / (v - u)) = twiceSignedArea u v w / |v - u|²`. -/
theorem im_vertexRatio (u v w : ℂ) :
    (vertexRatio u v w).im = twiceSignedArea u v w / normSq (v - u) := by
  simp only [vertexRatio, div_im, twiceSignedArea]
  ring

/-- For a counterclockwise triangle, `Im ((w - u) / (v - u)) > 0`. -/
theorem vertexRatio_im_pos {u v w : ℂ} (h : IsCCW u v w) : 0 < (vertexRatio u v w).im := by
  rw [im_vertexRatio]
  exact div_pos h (normSq_pos.2 (sub_ne_zero.2 h.ne))

/-- Vertex ratios are invariant under the similarities `x ↦ a x + b` with `a ≠ 0`. -/
theorem vertexRatio_similarity (a b u v w : ℂ) (ha : a ≠ 0) :
    vertexRatio (a * u + b) (a * v + b) (a * w + b) = vertexRatio u v w := by
  simp only [vertexRatio]
  rw [show a * w + b - (a * u + b) = a * (w - u) by ring,
    show a * v + b - (a * u + b) = a * (v - u) by ring, mul_div_mul_left _ _ ha]

/-- For a counterclockwise triangle `(u, v, w)`, the Euclidean angle at `u` is the argument of
`(w - u) / (v - u)`. -/
theorem angle_eq_arg_vertexRatio {u v w : ℂ} (h : IsCCW u v w) :
    EuclideanGeometry.angle v u w = (vertexRatio u v w).arg := by
  have hvu : v - u ≠ 0 := sub_ne_zero.2 h.ne
  have hwu : w - u ≠ 0 := sub_ne_zero.2 (h.cyclic.cyclic.ne).symm
  rw [EuclideanGeometry.angle, InnerProductGeometry.angle_comm, vsub_eq_sub, vsub_eq_sub,
    Complex.angle_eq_abs_arg hwu hvu, abs_of_nonneg]
  · rfl
  · exact Complex.arg_nonneg_iff.2 (vertexRatio_im_pos h).le

/-- For every `z : ℂ`, `Л(arg z⁻¹) = -Л(arg z)`. -/
theorem lobachevsky_arg_inv (z : ℂ) :
    lobachevsky (Complex.arg z⁻¹) = -lobachevsky (Complex.arg z) := by
  rw [Complex.arg_inv]
  split_ifs with h
  · rw [h, lobachevsky_pi, neg_zero]
  · rw [lobachevsky_neg]

/-- For every `z : ℂ`, `Л(arg (conj z)) = -Л(arg z)`. -/
theorem lobachevsky_arg_conj (z : ℂ) :
    lobachevsky (Complex.arg (starRingEnd ℂ z)) =
      -lobachevsky (Complex.arg z) := by
  rw [Complex.arg_conj]
  split_ifs with h
  · rw [h, lobachevsky_pi, neg_zero]
  · rw [lobachevsky_neg]

/-- The signed Lobachevsky triangle function of three points `a, b, c` of `ℂ`: the sum of `Л` of the
arguments of the three vertex ratios `(c - a)/(b - a)`, `(a - b)/(c - b)` and `(b - c)/(a - c)`.
For a counterclockwise triangle it is `Л` summed over the angles of the triangle
(`Complex.lobachevskyTriangle_eq_of_isCCW`), and it changes sign under a transposition of two
vertices (`Complex.lobachevskyTriangle_swap`). -/
def lobachevskyTriangle (a b c : ℂ) : ℝ :=
  lobachevsky (Complex.arg (vertexRatio a b c)) +
    lobachevsky (Complex.arg (vertexRatio b c a)) +
    lobachevsky (Complex.arg (vertexRatio c a b))

/-- The signed Lobachevsky triangle function is invariant under cyclic relabelling. -/
theorem lobachevskyTriangle_cyclic (a b c : ℂ) :
    lobachevskyTriangle b c a = lobachevskyTriangle a b c := by
  unfold lobachevskyTriangle
  ring

/-- The signed Lobachevsky triangle function is invariant under the similarities `x ↦ α x + β`,
`α ≠ 0`. -/
theorem lobachevskyTriangle_similarity (α β a b c : ℂ) (hα : α ≠ 0) :
    lobachevskyTriangle (α * a + β) (α * b + β) (α * c + β) =
      lobachevskyTriangle a b c := by
  unfold lobachevskyTriangle
  rw [vertexRatio_similarity α β a b c hα,
    vertexRatio_similarity α β b c a hα,
    vertexRatio_similarity α β c a b hα]

/-- Complex conjugation of the three points changes the sign of the signed Lobachevsky triangle
function. -/
theorem lobachevskyTriangle_conj (a b c : ℂ) :
    lobachevskyTriangle (starRingEnd ℂ a) (starRingEnd ℂ b)
        (starRingEnd ℂ c) =
      -lobachevskyTriangle a b c := by
  have hconj : ∀ x y z : ℂ, starRingEnd ℂ (vertexRatio x y z) =
      vertexRatio (starRingEnd ℂ x) (starRingEnd ℂ y)
        (starRingEnd ℂ z) := by
    intro x y z
    simp only [vertexRatio, map_div₀, map_sub]
  unfold lobachevskyTriangle
  rw [← hconj a b c, ← hconj b c a, ← hconj c a b, lobachevsky_arg_conj,
    lobachevsky_arg_conj, lobachevsky_arg_conj]
  ring

/-- If `z` is real, then `Л(arg z) = 0`. -/
theorem lobachevsky_arg_eq_zero_of_im_eq_zero {z : ℂ} (him : z.im = 0) :
    lobachevsky (Complex.arg z) = 0 := by
  have hzre : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
  rcases le_or_gt 0 z.re with hre | hre
  · rw [hzre, Complex.arg_ofReal_of_nonneg hre, lobachevsky_zero]
  · rw [hzre, Complex.arg_ofReal_of_neg hre, lobachevsky_pi]

/-- The signed Lobachevsky triangle function vanishes on collinear points. -/
theorem lobachevskyTriangle_eq_zero_of_twiceSignedArea_eq_zero {a b c : ℂ}
    (harea : twiceSignedArea a b c = 0) :
    lobachevskyTriangle a b c = 0 := by
  have h1 : (vertexRatio a b c).im = 0 := by
    rw [im_vertexRatio, harea, zero_div]
  have h2 : (vertexRatio b c a).im = 0 := by
    rw [im_vertexRatio, twiceSignedArea_cyclic a b c, harea, zero_div]
  have h3 : (vertexRatio c a b).im = 0 := by
    rw [im_vertexRatio,
      show twiceSignedArea c a b = twiceSignedArea a b c from
        (twiceSignedArea_cyclic b c a).trans (twiceSignedArea_cyclic a b c),
      harea, zero_div]
  unfold lobachevskyTriangle
  rw [lobachevsky_arg_eq_zero_of_im_eq_zero h1, lobachevsky_arg_eq_zero_of_im_eq_zero h2,
    lobachevsky_arg_eq_zero_of_im_eq_zero h3, add_zero, add_zero]

/-- Exchanging two vertices changes the sign of the signed Lobachevsky triangle function. -/
theorem lobachevskyTriangle_swap (a b c : ℂ) :
    lobachevskyTriangle a c b = -lobachevskyTriangle a b c := by
  have e1 : vertexRatio a c b = (vertexRatio a b c)⁻¹ := by
    simp only [vertexRatio, inv_div]
  have e2 : vertexRatio c b a = (vertexRatio c a b)⁻¹ := by
    simp only [vertexRatio, inv_div]
  have e3 : vertexRatio b a c = (vertexRatio b c a)⁻¹ := by
    simp only [vertexRatio, inv_div]
  unfold lobachevskyTriangle
  rw [e1, e2, e3, lobachevsky_arg_inv, lobachevsky_arg_inv,
    lobachevsky_arg_inv]
  ring

/-- For a counterclockwise triangle `(a, b, c)`, the signed Lobachevsky triangle function is
`Л(∠bac) + Л(∠cba) + Л(∠acb)`, the sum of `Л` over the Euclidean angles of the triangle. -/
theorem lobachevskyTriangle_eq_of_isCCW {a b c : ℂ} (h : IsCCW a b c) :
    lobachevskyTriangle a b c =
      lobachevsky (EuclideanGeometry.angle b a c) +
        lobachevsky (EuclideanGeometry.angle c b a) +
        lobachevsky (EuclideanGeometry.angle a c b) := by
  unfold lobachevskyTriangle
  rw [← angle_eq_arg_vertexRatio h, ← angle_eq_arg_vertexRatio h.cyclic,
    ← angle_eq_arg_vertexRatio h.cyclic.cyclic]

private theorem hasDerivAt_arg_of_hasDerivAt {g : ℝ → ℂ} {g' : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' t) (hslit : g t ∈ Complex.slitPlane) :
    HasDerivAt (fun s => Complex.arg (g s)) (g' / g t).im t := by
  have hlog := hg.clog_real hslit
  have him := (Complex.imCLM.hasFDerivAt (x := Complex.log (g t))).comp_hasDerivAt
    t hlog.hasFDerivAt
  simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using him

private theorem abs_two_mul_sin_arg_vertexRatio {u v w : ℂ} (huv : v ≠ u)
    (huw : w ≠ u) :
    |2 * Real.sin (Complex.arg (vertexRatio u v w))| =
      2 * |twiceSignedArea u v w| / (‖v - u‖ * ‖w - u‖) := by
  have hz : vertexRatio u v w ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr huw) (sub_ne_zero.mpr huv)
  have hnorm : ‖vertexRatio u v w‖ = ‖w - u‖ / ‖v - u‖ := by
    rw [vertexRatio, norm_div]
  have hpos1 : (0 : ℝ) < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
  have hpos2 : (0 : ℝ) < ‖w - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huw)
  have hns : Complex.normSq (v - u) = ‖v - u‖ ^ 2 := Complex.normSq_eq_norm_sq _
  have hsin : Real.sin (Complex.arg (vertexRatio u v w)) =
      twiceSignedArea u v w / (‖v - u‖ * ‖w - u‖) := by
    rw [Complex.sin_arg, im_vertexRatio, hnorm, hns]
    field_simp
  rw [hsin, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), abs_div,
    abs_mul, abs_of_pos hpos1, abs_of_pos hpos2, mul_div_assoc]

private theorem log_abs_two_mul_sin_arg_vertexRatio {u v w : ℂ} (huv : v ≠ u)
    (huw : w ≠ u) (harea : twiceSignedArea u v w ≠ 0) :
    Real.log |2 * Real.sin (Complex.arg (vertexRatio u v w))| =
      Real.log (2 * |twiceSignedArea u v w|) - Real.log ‖v - u‖ -
        Real.log ‖w - u‖ := by
  have hpos1 : (0 : ℝ) < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
  have hpos2 : (0 : ℝ) < ‖w - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huw)
  have hpos3 : (0 : ℝ) < 2 * |twiceSignedArea u v w| := by
    have : 0 < |twiceSignedArea u v w| := abs_pos.mpr harea
    linarith
  rw [abs_two_mul_sin_arg_vertexRatio huv huw, Real.log_div hpos3.ne'
    (by positivity), Real.log_mul hpos1.ne' hpos2.ne']
  ring

/-- The derivative of the signed Lobachevsky triangle function in its third vertex along a curve.
Let `x : ℝ → ℂ` have derivative `v` at `t`, with `p`, `q` and `x t` not collinear. Then
`s ↦ lobachevskyTriangle p q (x s)` has derivative
`Im (v / (x t - p)) (log |q - p| - log |x t - q|)`
`- Im (v / (x t - q)) (log |q - p| - log |x t - p|)` at `t`. -/
theorem hasDerivAt_lobachevskyTriangle {p q : ℂ} {x : ℝ → ℂ} {v : ℂ}
    {t : ℝ} (hx : HasDerivAt x v t) (harea : twiceSignedArea p q (x t) ≠ 0) :
    HasDerivAt (fun s => lobachevskyTriangle p q (x s))
      ((v / (x t - p)).im * (Real.log ‖q - p‖ - Real.log ‖x t - q‖) -
        (v / (x t - q)).im * (Real.log ‖q - p‖ - Real.log ‖x t - p‖)) t := by
  have hpq : q ≠ p := by rintro rfl; exact harea (by simp [twiceSignedArea])
  have hxp : x t ≠ p := by intro h; exact harea (by rw [h]; simp [twiceSignedArea])
  have hxq : x t ≠ q := by
    intro h; exact harea (by rw [h]; simp only [twiceSignedArea]; ring)
  have harea2 : twiceSignedArea q (x t) p = twiceSignedArea p q (x t) :=
    twiceSignedArea_cyclic p q (x t)
  have harea3 : twiceSignedArea (x t) p q = twiceSignedArea p q (x t) :=
    (twiceSignedArea_cyclic (x t) p q).symm
  have hn1 : vertexRatio p q (x t) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hxp) (sub_ne_zero.mpr hpq)
  have hn2 : vertexRatio q (x t) p ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hpq.symm) (sub_ne_zero.mpr hxq)
  have hn3 : vertexRatio (x t) p q ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hxq.symm) (sub_ne_zero.mpr hxp.symm)
  have him1 : (vertexRatio p q (x t)).im ≠ 0 := by
    rw [im_vertexRatio]
    exact div_ne_zero harea (Complex.normSq_pos.mpr (sub_ne_zero.mpr hpq)).ne'
  have him2 : (vertexRatio q (x t) p).im ≠ 0 := by
    rw [im_vertexRatio, harea2]
    exact div_ne_zero harea (Complex.normSq_pos.mpr (sub_ne_zero.mpr hxq)).ne'
  have him3 : (vertexRatio (x t) p q).im ≠ 0 := by
    rw [im_vertexRatio, harea3]
    exact div_ne_zero harea
      (Complex.normSq_pos.mpr (sub_ne_zero.mpr hxp.symm)).ne'
  have hg1 : HasDerivAt (fun s => vertexRatio p q (x s)) (v / (q - p)) t := by
    simpa only [vertexRatio] using (hx.sub_const p).div_const (q - p)
  have hg2 : HasDerivAt (fun s => vertexRatio q (x s) p)
      ((0 * (x t - q) - (p - q) * v) / (x t - q) ^ 2) t := by
    simpa only [vertexRatio] using
      (hasDerivAt_const t (p - q)).fun_div (hx.sub_const q) (sub_ne_zero.mpr hxq)
  have hg3 : HasDerivAt (fun s => vertexRatio (x s) p q)
      ((-v * (p - x t) - (q - x t) * -v) / (p - x t) ^ 2) t := by
    simpa only [vertexRatio] using
      (hx.const_sub q).fun_div (hx.const_sub p) (sub_ne_zero.mpr hxp.symm)
  have hα1 := hasDerivAt_arg_of_hasDerivAt hg1 (Or.inr him1)
  have hα2 := hasDerivAt_arg_of_hasDerivAt hg2 (Or.inr him2)
  have hα3 := hasDerivAt_arg_of_hasDerivAt hg3 (Or.inr him3)
  have e1 : (v / (q - p)) / vertexRatio p q (x t) = v / (x t - p) := by
    rw [vertexRatio]
    field_simp
  have e2 : ((0 * (x t - q) - (p - q) * v) / (x t - q) ^ 2) /
      vertexRatio q (x t) p = -(v / (x t - q)) := by
    rw [vertexRatio]
    field_simp
    ring
  have e3 : ((-v * (p - x t) - (q - x t) * -v) / (p - x t) ^ 2) /
      vertexRatio (x t) p q =
      -(v / (x t - p)) + (v / (x t - q)) := by
    rw [vertexRatio]
    field_simp
    ring
  rw [e1] at hα1
  rw [e2] at hα2
  rw [e3] at hα3
  have hsin1 : Real.sin (Complex.arg (vertexRatio p q (x t))) ≠ 0 := by
    rw [Complex.sin_arg]
    exact div_ne_zero him1 (norm_pos_iff.mpr hn1).ne'
  have hsin2 : Real.sin (Complex.arg (vertexRatio q (x t) p)) ≠ 0 := by
    rw [Complex.sin_arg]
    exact div_ne_zero him2 (norm_pos_iff.mpr hn2).ne'
  have hsin3 : Real.sin (Complex.arg (vertexRatio (x t) p q)) ≠ 0 := by
    rw [Complex.sin_arg]
    exact div_ne_zero him3 (norm_pos_iff.mpr hn3).ne'
  have hd1 : HasDerivAt
      (fun s => lobachevsky (Complex.arg (vertexRatio p q (x s))))
      ((-Real.log |2 * Real.sin (Complex.arg (vertexRatio p q (x t)))|) *
        (v / (x t - p)).im) t := by
    simpa only [Function.comp_def] using
      (hasDerivAt_lobachevsky hsin1).comp t hα1
  have hd2 : HasDerivAt
      (fun s => lobachevsky (Complex.arg (vertexRatio q (x s) p)))
      ((-Real.log |2 * Real.sin (Complex.arg (vertexRatio q (x t) p))|) *
        (-(v / (x t - q)).im)) t := by
    have h := (hasDerivAt_lobachevsky hsin2).comp t hα2
    rw [Complex.neg_im] at h
    simpa only [Function.comp_def] using h
  have hd3 : HasDerivAt
      (fun s => lobachevsky (Complex.arg (vertexRatio (x s) p q)))
      ((-Real.log |2 * Real.sin (Complex.arg (vertexRatio (x t) p q))|) *
        (-(v / (x t - p)).im + (v / (x t - q)).im)) t := by
    have h := (hasDerivAt_lobachevsky hsin3).comp t hα3
    rw [Complex.add_im, Complex.neg_im] at h
    simpa only [Function.comp_def] using h
  have hlog1 := log_abs_two_mul_sin_arg_vertexRatio hpq hxp harea
  have hlog2 : Real.log |2 * Real.sin (Complex.arg
      (vertexRatio q (x t) p))| =
      Real.log (2 * |twiceSignedArea p q (x t)|) - Real.log ‖q - p‖ -
        Real.log ‖x t - q‖ := by
    have h := log_abs_two_mul_sin_arg_vertexRatio hxq hpq.symm
      (by rw [harea2]; exact harea)
    rw [harea2, norm_sub_rev p q] at h
    rw [h]
    ring
  have hlog3 : Real.log |2 * Real.sin (Complex.arg
      (vertexRatio (x t) p q))| =
      Real.log (2 * |twiceSignedArea p q (x t)|) - Real.log ‖x t - p‖ -
        Real.log ‖x t - q‖ := by
    have h := log_abs_two_mul_sin_arg_vertexRatio hxp.symm hxq.symm
      (by rw [harea3]; exact harea)
    rw [harea3, norm_sub_rev p (x t), norm_sub_rev q (x t)] at h
    rw [h]
  have hsum := (hd1.add hd2).add hd3
  unfold lobachevskyTriangle
  refine hsum.congr_deriv ?_
  rw [hlog1, hlog2, hlog3]
  ring

/-- `z ↦ Л(arg z)` is continuous at every `z ≠ 0`, including the negative real axis, where `arg`
jumps by `2π`, because `Л` is `π`-periodic. -/
theorem continuousAt_lobachevsky_arg {z0 : ℂ} (hz : z0 ≠ 0) :
    ContinuousAt (fun z => lobachevsky (Complex.arg z)) z0 := by
  by_cases hslit : z0 ∈ Complex.slitPlane
  · exact continuous_lobachevsky.continuousAt.comp
      (Complex.continuousAt_arg hslit)
  · have him0 : z0.im = 0 := by
      have h := hslit
      rw [Complex.mem_slitPlane_iff] at h
      push Not at h
      exact h.2
    have hre0 : z0.re < 0 := by
      have hre : z0.re ≤ 0 := by
        have h := hslit
        rw [Complex.mem_slitPlane_iff] at h
        push Not at h
        exact h.1
      rcases hre.lt_or_eq with h | h
      · exact h
      · exfalso
        apply hz
        apply Complex.ext
        · rw [h]
          simp
        · rw [him0]
          simp
    have hz0eq : z0 = (z0.re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [him0]
    have hne : ∀ᶠ z in 𝓝 z0, z ≠ 0 :=
      isOpen_compl_singleton.mem_nhds (by simpa using hz)
    have hrhs : Filter.Tendsto (fun z => z.re / ‖z‖) (𝓝 z0)
        (𝓝 (-1)) := by
      have hlim : Filter.Tendsto (fun z => z.re / ‖z‖) (𝓝 z0)
          (𝓝 (z0.re / ‖z0‖)) :=
        (Complex.continuous_re.tendsto z0).div (continuous_norm.tendsto z0)
          (norm_ne_zero_iff.mpr hz)
      have hrw : z0.re / ‖z0‖ = -1 := by
        have hnorm : ‖z0‖ = -z0.re := by
          rw [hz0eq, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hre0]
          simp
        rw [hnorm, div_neg, div_self hre0.ne]
      rwa [hrw] at hlim
    have hcos : Filter.Tendsto (fun z => Real.cos |Complex.arg z|)
        (𝓝 z0) (𝓝 (-1)) :=
      Filter.Tendsto.congr' (hne.mono (fun z hz' => by
        change z.re / ‖z‖ = Real.cos |Complex.arg z|
        rw [Real.cos_abs, Complex.cos_arg hz'])) hrhs
    have habs : Filter.Tendsto (fun z => |Complex.arg z|) (𝓝 z0)
        (𝓝 Real.pi) := by
      have h := (Real.continuous_arccos.tendsto (-1)).comp hcos
      rw [Real.arccos_neg_one] at h
      exact Filter.Tendsto.congr (fun z =>
        Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi z)) h
    have key : Filter.Tendsto (fun z => |lobachevsky (Complex.arg z)|)
        (𝓝 z0) (𝓝 0) := by
      have e : (fun z => |lobachevsky (Complex.arg z)|) =
          fun z => |lobachevsky (|Complex.arg z|)| := by
        funext z
        rcases le_total 0 (Complex.arg z) with h | h
        · rw [abs_of_nonneg h]
        · have h2 : Complex.arg z = -|Complex.arg z| := by
            simp [abs_of_nonpos h]
          have h3 : lobachevsky (Complex.arg z) =
              -lobachevsky (|Complex.arg z|) := by
            conv_lhs => rw [h2, lobachevsky_neg]
          rw [h3, abs_neg]
      rw [e]
      have h := ((continuous_lobachevsky.tendsto Real.pi).comp habs).abs
      rwa [lobachevsky_pi, abs_zero] at h
    have hgoal : Filter.Tendsto (fun z => lobachevsky (Complex.arg z))
        (𝓝 z0) (𝓝 0) :=
      squeeze_zero_norm (fun z =>
        (Real.norm_eq_abs (lobachevsky (Complex.arg z))).le) key
    have hval : lobachevsky (Complex.arg z0) = 0 := by
      rw [hz0eq, Complex.arg_ofReal_of_neg hre0, lobachevsky_pi]
    rw [← hval] at hgoal
    exact hgoal

/-- For `a ≠ b`, `c ↦ lobachevskyTriangle a b c` is continuous at every `c₀ ∉ {a, b}`. -/
theorem continuousAt_lobachevskyTriangle {a b c0 : ℂ} (hab : b ≠ a)
    (hca : c0 ≠ a) (hcb : c0 ≠ b) :
    ContinuousAt (fun c => lobachevskyTriangle a b c) c0 := by
  have hn1 : vertexRatio a b c0 ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hca) (sub_ne_zero.mpr hab)
  have hn2 : vertexRatio b c0 a ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hcb)
  have hn3 : vertexRatio c0 a b ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hcb.symm) (sub_ne_zero.mpr hca.symm)
  have k1 : ContinuousAt
      (fun c => lobachevsky (Complex.arg (vertexRatio a b c))) c0 := by
    have hcont : ContinuousAt (fun c => vertexRatio a b c) c0 := by
      simp only [vertexRatio]
      exact (continuousAt_id.sub_const a).div_const (b - a)
    exact ContinuousAt.comp (f := fun c => vertexRatio a b c)
      (continuousAt_lobachevsky_arg hn1) hcont
  have k2 : ContinuousAt
      (fun c => lobachevsky (Complex.arg (vertexRatio b c a))) c0 := by
    have hcont : ContinuousAt (fun c => vertexRatio b c a) c0 := by
      simp only [vertexRatio]
      exact ContinuousAt.div (f := fun _ => a - b) (g := fun c => c - b) continuousAt_const
        (continuousAt_id.sub_const b) (sub_ne_zero.mpr hcb)
    apply ContinuousAt.comp (f := fun c => vertexRatio b c a)
      (continuousAt_lobachevsky_arg hn2)
    exact hcont
  have k3 : ContinuousAt
      (fun c => lobachevsky (Complex.arg (vertexRatio c a b))) c0 := by
    have hcont : ContinuousAt (fun c => vertexRatio c a b) c0 := by
      simp only [vertexRatio]
      exact ContinuousAt.div (f := fun c => b - c) (g := fun c => a - c)
        (continuousAt_const.sub continuousAt_id) (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.mpr hca.symm)
    apply ContinuousAt.comp (f := fun c => vertexRatio c a b)
      (continuousAt_lobachevsky_arg hn3)
    exact hcont
  exact (k1.add k2).add k3

end Complex

end
