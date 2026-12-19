/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Tactic.Module

/-!
# Prescribing a mean-value point on every chord

The scalar mean value theorem provides a point on each chord, but it need not be at a fixed
fraction of that chord. Among differentiable real-valued functions on a real normed space,
the midpoint works on every chord exactly for affine-quadratic functions. Any other fixed
fraction works on every chord exactly for affine functions.
-/

public section

open Set Metric

namespace PrescribedChordWitness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A mean-value point on a chord with a scalar clock.**
Let $p,v$ belong to a real normed space, let $f$ be real-valued, and put $z(t)=p+tv$.
Assume $f\circ z$ and a real function $g$ are continuous on $[0,1]$, $f$ is differentiable
at $z(t)$ for $0<t<1$, and $g$ has derivative $g'(t)$ there. Then for some $0<t<1$,
$(g(1)-g(0))Df(z(t))v=(f(p+v)-f(p))g'(t)$. No division by a clock increment is needed.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Exercise
8.3.15, p. 45, asks for the scalar mean-value identity on a segment in an open Euclidean
domain. The normed-space, two-function formulation follows from Cauchy's mean value theorem. -/
theorem exists_clock_witness (f : E → ℝ) (p v : E) (g g' : ℝ → ℝ)
    (hc : ContinuousOn (fun t : ℝ => f (p + t • v)) (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f (p + t • v))
    (hg : ContinuousOn g (Icc 0 1)) (hg' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t) :
    ∃ t ∈ Ioo (0 : ℝ) 1, (g 1 - g 0) * fderiv ℝ f (p + t • v) v =
      (f (p + v) - f p) * g' t := by
  have hv (t : ℝ) : HasDerivAt (fun s : ℝ => p + s • v) v t := by
    simpa using (((hasDerivAt_id t).smul_const v).const_add p)
  obtain ⟨t, ht, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ zero_lt_one hc
    (fun t ht => (hd t ht).hasFDerivAt.comp_hasDerivAt t (hv t)) g g' hg hg'
  exact ⟨t, ht, by simpa using he⟩

private theorem centered {f : E → ℝ}
    (hw : ∀ p v : E, f (p + v) - f p = fderiv ℝ f (p + (1 / 2 : ℝ) • v) v) (x y : E) :
    f (x + y) - f (x - y) = 2 * fderiv ℝ f x y := by
  have h := hw (x - y) ((2 : ℝ) • y)
  rwa [show x - y + (2 : ℝ) • y = x + y by module,
    show x - y + (1 / 2 : ℝ) • (2 : ℝ) • y = x by module, map_smul, smul_eq_mul] at h

private theorem symmetric_change {f : E → ℝ}
    (hw : ∀ p v : E, f (p + v) - f p = fderiv ℝ f (p + (1 / 2 : ℝ) • v) v) (x y : E) :
    (fderiv ℝ f x - fderiv ℝ f 0) y = (fderiv ℝ f y - fderiv ℝ f 0) x := by
  have h := centered hw 0 (x - y)
  rw [zero_add, zero_sub, neg_sub, map_sub] at h
  have h' := centered hw y x; rw [add_comm y x] at h'
  simp only [sub_apply]; linarith [centered hw x y]

private theorem bilinear_change {f : E → ℝ} (hc : Continuous f)
    (hw : ∀ p v : E, f (p + v) - f p = fderiv ℝ f (p + (1 / 2 : ℝ) • v) v) :
    ∃ B : E →L[ℝ] E →L[ℝ] ℝ, ∀ x y, B x y = (fderiv ℝ f x - fderiv ℝ f 0) y := by
  let T := fun x => fderiv ℝ f x - fderiv ℝ f 0
  have sym (x y : E) : T x y = T y x := symmetric_change hw x y
  let A : E →ₗ[ℝ] E →L[ℝ] ℝ :=
    { toFun := T
      map_add' := fun x y => by
        ext z; change T (x + y) z = T x z + T y z
        rw [sym (x + y), map_add, sym z x, sym z y]
      map_smul' := fun c x => by
        ext z; change T (c • x) z = c • T x z
        rw [sym (c • x), map_smul, sym z x] }
  have hfun : (fun z : E × E => T z.1 z.2) = fun z =>
      (f (z.1 + z.2) - f (z.1 - z.2)) / 2 - fderiv ℝ f 0 z.2 := by
    funext z
    change fderiv ℝ f z.1 z.2 - fderiv ℝ f 0 z.2 = _
    linarith [centered hw z.1 z.2]
  have hcont : Continuous (fun z : E × E => T z.1 z.2) := by rw [hfun]; fun_prop
  obtain ⟨r, hr, hb⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (0, 0))) 1 one_pos
  have hρ : 0 < r / 2 := by positivity
  have hbound (x : E) (hx : x ∈ ball 0 (r / 2)) : ‖A x‖ ≤ 1 / (r / 2) := by
    apply ContinuousLinearMap.opNorm_bound_of_ball_bound hρ; intro y hy
    have H := hb (x := (x, y)) (show dist (x, y) (0, 0) < r by
      rw [Prod.dist_eq]; apply max_lt
      · exact (mem_ball.mp hx).trans (by linarith)
      · exact (mem_closedBall.mp hy).trans_lt (by linarith))
    simpa [A, T] using H.le
  obtain ⟨C, hC⟩ := A.bound_of_ball_bound hρ _ hbound
  exact ⟨A.mkContinuous C hC, fun _ _ => rfl⟩

private theorem quad_deriv (a : ℝ) (L : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) (x : E) :
    HasFDerivAt (fun y => a + L y + B y y) (L + (B x + B.flip x)) x := by
  have h := (L.hasFDerivAt (x := x)).const_add a |>.fun_add
    (B.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x))
  have he : (ContinuousLinearMap.precompR E B x (ContinuousLinearMap.id ℝ E) +
      ContinuousLinearMap.precompL E B (ContinuousLinearMap.id ℝ E) x) = B x + B.flip x := by
    ext v; rfl
  simpa only [id_eq, he] using h

/-- **Midpoints witness all scalar chord increments exactly for affine-quadratic functions.**
Let $E$ be a real normed space and $f:E\to\mathbb R$. Then $f$ is differentiable and
$f(p+v)-f(p)=Df(p+v/2)v$ for all $p,v\in E$ if and only if
$f(x)=a+Lx+B(x,x)$ for some real $a$, continuous real linear functional $L$, and symmetric
continuous real bilinear form $B$. Continuity of the derivative is not assumed.

Source: proved here. -/
theorem midpoint_iff (f : E → ℝ) :
    (Differentiable ℝ f ∧ ∀ p v : E, f (p + v) - f p = fderiv ℝ f (p + (1 / 2 : ℝ) • v) v) ↔
    ∃ (a : ℝ) (L : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ),
      (∀ x y, B x y = B y x) ∧ ∀ x, f x = a + L x + B x x := by
  constructor
  · rintro ⟨hd, hw⟩; obtain ⟨B, he⟩ := bilinear_change hd.continuous hw
    refine ⟨f 0, fderiv ℝ f 0, (1 / 2 : ℝ) • B, ?_, ?_⟩
    · intro x y; simp only [smul_apply, smul_eq_mul, he]; rw [symmetric_change hw x y]
    · intro x; have h := hw 0 x; simp only [zero_add] at h
      have h' := he ((1 / 2 : ℝ) • x) x
      rw [map_smul, smul_apply, smul_eq_mul, sub_apply] at h'
      simp only [smul_apply, smul_eq_mul]; linarith
  · rintro ⟨a, L, B, -, h⟩; have he := funext h; rw [he]
    refine ⟨fun x => (quad_deriv a L B x).differentiableAt, ?_⟩
    intro p v; rw [(quad_deriv a L B _).fderiv]
    simp [map_add, map_smul, smul_eq_mul]; ring

/-- **A prescribed nonmidpoint fraction works on every chord exactly for affine functions.**
Let $E$ be a real normed space, $f:E\to\mathbb R$, and $\theta\in\mathbb R$ with
$\theta\ne 1/2$. Then $f$ is differentiable and $f(p+v)-f(p)=Df(p+\theta v)v$ for every
$p,v\in E$ if and only if $f(x)=a+Lx$ for a real constant $a$ and continuous real linear
functional $L$. This includes the endpoint fractions zero and one.

Source: proved here. -/
theorem nonmidpoint_iff (f : E → ℝ) {θ : ℝ} (hθ : θ ≠ 1 / 2) :
    (Differentiable ℝ f ∧ ∀ p v : E, f (p + v) - f p = fderiv ℝ f (p + θ • v) v) ↔
      ∃ (a : ℝ) (L : E →L[ℝ] ℝ), ∀ x, f x = a + L x := by
  constructor
  · rintro ⟨-, hw⟩; refine ⟨f 0, fderiv ℝ f 0, ?_⟩; intro x
    have hx := hw 0 x; simp only [zero_add] at hx
    by_cases ht : θ = 0
    · simpa [ht, sub_eq_iff_eq_add, add_comm] using hx
    have hd : 1 - 2 * θ ≠ 0 := by intro H; apply hθ; linarith
    let k := θ / (1 - 2 * θ)
    have hk : k ≠ 0 := div_ne_zero ht hd
    have hk' : (1 - 2 * θ) * k = θ := by dsimp [k]; field_simp
    let v := k • x; let p := -(θ • v)
    have h1 := hw p v; have h2 := hw (p + v) (-v)
    have hA : p + θ • v = 0 := neg_add_cancel _
    have hB : p + v + θ • (-v) = θ • x := by
      calc
        _ = (1 - 2 * θ) • v := by dsimp only [p]; module
        _ = θ • x := by rw [show v = k • x from rfl, smul_smul, hk']
    rw [hA] at h1; rw [hB, add_neg_cancel_right, map_neg] at h2
    have h3 : fderiv ℝ f 0 v = fderiv ℝ f (θ • x) v := by linarith
    change fderiv ℝ f 0 (k • x) = fderiv ℝ f (θ • x) (k • x) at h3
    simp only [map_smul, smul_eq_mul] at h3
    linarith [mul_left_cancel₀ hk h3]
  · rintro ⟨a, L, h⟩; rw [funext h]
    refine ⟨fun x => (L.hasFDerivAt.const_add a (x := x)).differentiableAt, ?_⟩
    intro p v; rw [(L.hasFDerivAt.const_add a (x := p + θ • v)).fderiv]; simp

end PrescribedChordWitness
