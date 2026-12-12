/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
public import MathlibExt.MeasureTheory.Measure.Lebesgue.TriangleArea
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Green's formula for triangle circulation

Parametrizing the triangle by a square gives a Green identity for an arbitrary continuously
differentiable one-form. For an affine one-form its integral along the three directed edges
detects precisely the antisymmetric part of its bilinear coefficient. In the plane, $x\,dy$
recovers the signed area, including for degenerate triangles.
-/

public section

open Set MeasureTheory

namespace TriangleCirculation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "loop₃" => (fun a b c : E =>
  Path.trans (Path.trans (Path.segment a b) (Path.segment b c)) (Path.segment c a))

private theorem regular_edge {η : E → E →L[ℝ] ℝ} (hη : Continuous η) (a b : E) :
    CurveIntegrable η (Path.segment a b) := by
  apply curveIntegrable_segment.mpr; apply Continuous.intervalIntegrable
  simp only [AffineMap.lineMap_apply_module]; fun_prop

/-- **Green's formula on a parametrized triangle.**
In a real normed space take $u=b-a$, $v=c-b$, and $P(s,t)=a+s(u+tv)$. For a continuously
differentiable real one-form $\eta$, its integral on the directed edges $a\to b\to c\to a$
equals the integral over $0\le s,t\le1$ of
$s\big(D\eta(P(s,t))[u](v)-D\eta(P(s,t))[v](u)\big)$. No independence of the sides is required.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.6, Exercise
10.6.5, p. 133, asks for the area of a planar triangle via Green's theorem. This parametrized
formula for arbitrary real one-forms and triangles in a normed space is derived here. -/
theorem green_triangle {η : E → E →L[ℝ] ℝ} (hη : ContDiff ℝ 1 η) (a b c : E) :
    let u := b - a
    let v := c - b
    let P := fun s t : ℝ => a + s • (u + t • v)
    curveIntegral η (loop₃ a b c) = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      s * (fderiv ℝ η (P s t) u v - fderiv ℝ η (P s t) v u) := by
  let u := b - a
  let v := c - b
  let U (q : ℝ × ℝ) := u + q.2 • v
  let V (q : ℝ × ℝ) := q.1 • v
  let P (q : ℝ × ℝ) := a + q.1 • U q
  let l := ContinuousLinearMap.fst ℝ ℝ ℝ
  let m := ContinuousLinearMap.snd ℝ ℝ ℝ
  let dU := m.smulRight v
  let dV := l.smulRight v
  let dP (q : ℝ × ℝ) := q.1 • dU + l.smulRight (U q)
  have hu (q) : HasFDerivAt U dU q := (hasFDerivAt_snd.smul_const v).const_add u
  have hv (q) : HasFDerivAt V dV q := hasFDerivAt_fst.smul_const v
  have hp (q) : HasFDerivAt P (dP q) q := (hasFDerivAt_fst.smul (hu q)).const_add a
  let f (q : ℝ × ℝ) := η (P q) (V q)
  let g (q : ℝ × ℝ) := -η (P q) (U q)
  let D (q : ℝ × ℝ) := (fderiv ℝ η (P q)).comp (dP q)
  have hD (q) : HasFDerivAt (fun p => η (P p)) (D q) q :=
    ((hη.differentiable one_ne_zero (P q)).hasFDerivAt).comp q (hp q)
  have hf (q) : HasFDerivAt f ((η (P q)).comp dV + (D q).flip (V q)) q :=
    (hD q).clm_apply (hv q)
  have hg (q) : HasFDerivAt g (-((η (P q)).comp dU + (D q).flip (U q))) q :=
    ((hD q).clm_apply (hu q)).neg
  let rhs (q : ℝ × ℝ) := q.1 * (fderiv ℝ η (P q) u v - fderiv ℝ η (P q) v u)
  have curl (q : ℝ × ℝ) : fderiv ℝ f q (1, 0) + fderiv ℝ g q (0, 1) = rhs q := by
    rw [(hf q).fderiv, (hg q).fderiv]
    simp [rhs, dU, dV, D, dP, l, m, U, V, smul_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.smulRight_apply]; ring
  have hcP : Continuous P := continuous_iff_continuousAt.mpr fun q => (hp q).continuousAt
  have hc : Continuous rhs := by
    have hh := hη.continuous_fderiv one_ne_zero
    dsimp only [rhs]; fun_prop
  have G := integral2_divergence_prod_of_hasFDerivAt f g (fderiv ℝ f) (fderiv ℝ g) 0 0 1 1
    (continuous_iff_continuousAt.mpr (fun q => (hf q).continuousAt)).continuousOn
    (continuous_iff_continuousAt.mpr (fun q => (hg q).continuousAt)).continuousOn
    (fun q _ => (hf q).differentiableAt.hasFDerivAt)
    (fun q _ => (hg q).differentiableAt.hasFDerivAt)
    (by simp only [curl]
        exact hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  have top : ∀ t : ℝ, g (t, 1) = -η (AffineMap.lineMap a c t) (c - a) := by
    intro t
    have e : u + v = c - a := by dsimp [u, v]; abel
    simp only [g, P, U, one_smul, e, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    rw [add_comm a]
  have bot : ∀ t : ℝ, g (t, 0) = -η (AffineMap.lineMap a b t) (b - a) := by
    intro t; simp [g, P, U, u, AffineMap.lineMap_apply, add_comm]
  have right : ∀ t : ℝ, f (1, t) = η (AffineMap.lineMap b c t) (c - b) := by
    intro t; change (η (a + (1 : ℝ) • (u + t • v))) ((1 : ℝ) • v) = _
    rw [one_smul, one_smul, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      show a + (u + t • v) = t • (c - b) + b by dsimp [u, v]; abel]
  have left : ∀ t : ℝ, f (0, t) = 0 := by intro t; simp [f, V]
  simp_rw [curl, top, bot, right, left] at G
  rw [curveIntegral_trans ((regular_edge hη.continuous a b).trans (regular_edge hη.continuous b c))
    (regular_edge hη.continuous c a), curveIntegral_trans (regular_edge hη.continuous a b)
    (regular_edge hη.continuous b c), ← Path.segment_symm a c, curveIntegral_symm]
  simp only [curveIntegral_segment]
  simp only [intervalIntegral.integral_neg, intervalIntegral.integral_zero, sub_zero] at G
  change _ = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, rhs (s,t)
  linarith only [G]

/-- **Circulation around a triangle is the antisymmetric part of an affine one-form.**
Let $B$ be a continuous real bilinear form on a real normed space and $k$ a continuous linear
functional. Around the directed segments $a\to b\to c\to a$, the integral of
$\eta_x(v)=B(x,v)+k(v)$ is $[B(b-a,c-a)-B(c-a,b-a)]/2$. Repeated vertices are allowed.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.6, Exercise
10.6.5, p. 133, asks for the planar triangle area formula using Green's theorem. The affine
one-form identity in arbitrary real normed spaces is derived here. -/
theorem affine_circulation (B : E →L[ℝ] E →L[ℝ] ℝ) (k : E →L[ℝ] ℝ) (a b c : E) :
    curveIntegral (fun x => B x + k) (loop₃ a b c) =
      (B (b - a) (c - a) - B (c - a) (b - a)) / 2 := by
  have hd (q : E) : fderiv ℝ (fun x => B x + k) q = B := (B.hasFDerivAt.add_const k).fderiv
  rw [green_triangle (η := fun x => B x + k) (by fun_prop)]
  simp only [hd, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [intervalIntegral.integral_mul_const, integral_id]
  simp only [map_sub, sub_apply]; ring

/-- **Triangles based at the origin test symmetry of a bilinear form.**
For a continuous real bilinear form $B$ and a continuous linear functional $k$, the integrals
of $B(x,\cdot)+k$ around all directed triangles $0\to u\to v\to0$ vanish if and only if
$B(u,v)=B(v,u)$ for all $u,v$. A symmetric $B$ therefore has zero circulation around every
triangle, regardless of its base point.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.6, Exercise
10.6.5, p. 133, concerns the area of a triangle. The symmetry criterion for affine one-forms
is derived here. -/
theorem vanishing_iff_symmetric (B : E →L[ℝ] E →L[ℝ] ℝ) (k : E →L[ℝ] ℝ) :
    (∀ u v : E, curveIntegral (fun x => B x + k) (loop₃ 0 u v) = 0) ↔ ∀ u v, B u v = B v u := by
  simp only [affine_circulation, sub_zero, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false,
    sub_eq_zero]

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- **Planar triangle area from its oriented boundary integral.**
For ordered vertices $a,b,c$ in the Euclidean plane, integrate $x\,dy$ along the segments
$a\to b\to c\to a$. Twice this integral is the cyclic sum of $a_x b_y-a_y b_x$ over the
three edges. Its absolute value (before doubling) is the Lebesgue area of the convex hull.
This includes collinear or repeated vertices, for which both quantities vanish.

Source: the determinant area formula is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.6, Exercise 10.6.5, p. 133. The
preceding exercise, cited in its hint, uses the area form $x\,dy$. The boundary computation
here uses that form and the existing determinant formula to verify the triangle case of Green's
identity directly. -/
theorem area_via_boundary (a b c : Plane) :
    let J := curveIntegral (fun x : Plane => x 0 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
      (((Path.segment a b).trans (Path.segment b c)).trans (Path.segment c a))
    2 * J = a 0 * b 1 + b 0 * c 1 + c 0 * a 1 - a 1 * b 0 - b 1 * c 0 - c 1 * a 0 ∧
      |J| = volume.real (convexHull ℝ ({a, b, c} : Set Plane)) := by
  let B := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  have H := affine_circulation B 0 a b c
  simp only [add_zero] at H
  dsimp only
  change curveIntegral (fun x : Plane => x 0 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) _ =
    ((b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1)) / 2 at H
  rw [H]; constructor
  · ring
  · rw [measureReal_def, toReal_volume_convexHull_triangle, abs_div]
    simp only [PiLp.sub_apply]; congr 2 <;> ring

end TriangleCirculation
