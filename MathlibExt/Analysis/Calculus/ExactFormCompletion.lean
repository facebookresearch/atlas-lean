/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Completing a planar differential with prescribed horizontal coefficient

For the horizontal coefficient $e^{xy}$, integrating from the vertical axis gives a smooth
potential. Its vertical coefficient has a removable singularity in the elementary formula at
$y=0$. All other continuously differentiable potentials differ by a function of $y$ alone.
-/

public section

open Real MeasureTheory Filter Set
open scoped ContDiff Topology

namespace ExactFormCompletion

local notation "P" => (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..(Prod.fst p), exp (t * Prod.snd p))
local notation "Q" => (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..(Prod.fst p), t * exp (t * Prod.snd p))

private theorem smooth_primitive : ContDiff ℝ ∞ P := by
  have H : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => exp ((p.2 * p.1.1) * p.1.2)) := by fun_prop
  have he (p : ℝ × ℝ) : P p = p.1 * ∫ s in (0 : ℝ)..1, exp ((s * p.1) * p.2) := by
    simpa only [zero_mul, one_mul, smul_eq_mul] using
      (intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
        (fun t : ℝ => exp (t * p.2)) p.1).symm
  rw [funext he]; exact contDiff_fst.mul H.parametric_intervalIntegral

private theorem vertical (x y : ℝ) : HasDerivAt (fun s => P (x, s)) (Q (x, y)) y := by
  let f (s t : ℝ) := exp (t * s)
  have hF : ContDiff ℝ 1 f.uncurry := by dsimp [f, Function.uncurry]; fun_prop
  have H := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := f)
    (a := 0) (b := x) (x₀ := y) univ_mem hF.contDiffOn
  have hd (t : ℝ) : HasDerivAt (fun s => f s t) (exp (t*y) * t) y := by
    simpa [f] using ((hasDerivAt_id y).const_mul t).exp
  have he (t : ℝ) : fderiv ℝ (fun s => f s t) y =
      ContinuousLinearMap.toSpanSingleton ℝ (exp (t*y) * t) := (hd t).hasFDerivAt.fderiv
  have hc : Continuous (fun t => fderiv ℝ (fun s => f s t) y) := by
    simp_rw [he]
    exact (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp (by fun_prop)
  apply H.hasDerivAt.congr_deriv
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable ..)]
  apply intervalIntegral.integral_congr; intro t _
  change fderiv ℝ (fun s => f s t) y 1 = t * exp (t * y)
  rw [he]; simp [mul_comm]

private theorem horiz_slice {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ F p) :
    HasDerivAt (fun s => F (s, p.2)) (fderiv ℝ F p (1, 0)) p.1 :=
  hf.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const _ p.2))

private theorem vert_slice {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ F p) :
    HasDerivAt (fun s => F (p.1, s)) (fderiv ℝ F p (0, 1)) p.2 :=
  hf.hasFDerivAt.comp_hasDerivAt p.2
    (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))

/-- **A smooth normalized potential with horizontal coefficient $e^{xy}$.**
The function $P(x,y)=\int_0^x e^{ty}\,dt$ is smooth on the plane, vanishes at $(0,y)$, and
has differential $dP=e^{xy}\,dx+Q(x,y)\,dy$ with $Q(x,y)=\int_0^x t e^{ty}\,dt$.

Source: finding a vertical coefficient for which $e^{xy}\,dx+Q\,dy$ is the differential of a
continuously differentiable function is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.3, Exercise 9.3.2, p. 89. The
normalized integral formulas and smoothness of all orders are derived here. -/
theorem normalized_potential : ContDiff ℝ ∞ P ∧ (∀ y : ℝ, P (0, y) = 0) ∧
    ∀ p v : ℝ × ℝ, fderiv ℝ P p v = exp (p.1 * p.2) * v.1 + Q p * v.2 := by
  refine ⟨smooth_primitive, fun y => by simp, fun p v => ?_⟩
  have hd := smooth_primitive.differentiable (by simp) p
  have hc : Continuous (fun t : ℝ => exp (t * p.2)) := by fun_prop
  have h₁ := (horiz_slice hd).unique (intervalIntegral.integral_hasDerivAt_right
    (a := 0) (hc.intervalIntegrable ..) (hc.stronglyMeasurableAtFilter ..) hc.continuousAt)
  have h₂ := (vert_slice hd).unique (vertical p.1 p.2)
  have e : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  calc
    _ = fderiv ℝ P p (v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ)) := congrArg _ e
    _ = _ := by rw [map_add, map_smul, map_smul, h₁, h₂]; simp [mul_comm]

/-- **Closed formula for the normalized vertical coefficient, including the axis.**
The integral $Q(x,y)=\int_0^x t e^{ty}\,dt$ equals $((xy-1)e^{xy}+1)/y^2$ if $y\ne0$;
on the line $y=0$ it equals $x^2/2$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.3, Exercise
9.3.2, p. 89, asks for a completion of the differential. The evaluation of its normalized
vertical coefficient, including the separate axis value, is derived here. -/
theorem vertical_formula (x y : ℝ) : Q (x, y) =
    if y = 0 then x ^ 2 / 2 else ((x * y - 1) * exp (x * y) + 1) / y ^ 2 := by
  by_cases hy : y = 0
  · subst y; simp [integral_id]
  rw [ite_eq_right hy]
  let g (t : ℝ) := ((t*y - 1) * exp (t*y)) / y^2
  have hg (t : ℝ) : HasDerivAt g (t * exp (t*y)) t := by
    have h := (hasDerivAt_id t).mul_const y
    apply (((h.sub_const 1).mul h.exp).div_const (y^2)).congr_deriv
    dsimp; field_simp; ring
  have hc : Continuous (fun t : ℝ => t * exp (t*y)) := by fun_prop
  change (∫ t in (0 : ℝ)..x, t * exp (t*y)) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t) (hc.intervalIntegrable ..)]
  simp [g]; ring

/-- **All exact completions with prescribed horizontal coefficient $e^{xy}$.**
A function $W$ on the real plane gives a form $e^{xy}\,dx+W(x,y)\,dy$ with a $C^1$ potential
if and only if $W(x,y)=\int_0^x t e^{ty}\,dt+h'(y)$ for some $C^1$ real function $h$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.3, Exercise
9.3.2, p. 89, asks for one such coefficient. The classification of all coefficients is derived
here. -/
theorem exact_iff (W : ℝ × ℝ → ℝ) :
    (∃ F : ℝ × ℝ → ℝ, ContDiff ℝ 1 F ∧ ∀ p v : ℝ × ℝ,
      fderiv ℝ F p v = exp (p.1 * p.2) * v.1 + W p * v.2) ↔
    ∃ h : ℝ → ℝ, ContDiff ℝ 1 h ∧ ∀ p : ℝ × ℝ, W p = Q p + deriv h p.2 := by
  have hp : ContDiff ℝ 1 P := smooth_primitive.of_le (by simp)
  constructor
  · rintro ⟨F, hf, he⟩
    let G := F - P
    have hg : ContDiff ℝ 1 G := hf.sub hp
    have de (p v : ℝ × ℝ) : fderiv ℝ G p v = W p * v.2 - Q p * v.2 := by
      change fderiv ℝ (F - P) p v = _
      rw [fderiv_sub (hf.differentiable one_ne_zero p) (hp.differentiable one_ne_zero p)]
      simp only [sub_apply, he, normalized_potential.2.2]; ring
    let h (y : ℝ) := G (0, y)
    refine ⟨h, hg.fun_comp (by fun_prop), fun p => ?_⟩
    have const_x (x y : ℝ) : G (x, y) = h y := by
      have hz (s : ℝ) : HasDerivAt (fun u => G (u, y)) 0 s := by
        simpa [de] using horiz_slice (hg.differentiable one_ne_zero (s, y))
      exact is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt) (fun s => (hz s).deriv) x 0
    have hv : HasDerivAt h (W p - Q p) p.2 := by
      have H := vert_slice (hg.differentiable one_ne_zero p)
      simpa only [const_x, de, mul_one] using H
    rw [hv.deriv]; ring
  · rintro ⟨h, hh, he⟩
    let H (p : ℝ × ℝ) := h p.2
    have hs : ContDiff ℝ 1 H := hh.fun_comp contDiff_snd
    refine ⟨P + H, hp.add hs, fun p v => ?_⟩
    rw [fderiv_add (hp.differentiable one_ne_zero p) (hs.differentiable one_ne_zero p)]
    have hD := ((hh.differentiable one_ne_zero p.2).hasDerivAt.hasFDerivAt.comp p
      (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).fderiv
    change fderiv ℝ H p = _ at hD
    simp only [add_apply, hD, ContinuousLinearMap.comp_apply,
      show (ContinuousLinearMap.snd ℝ ℝ ℝ) v = v.2 from rfl,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      normalized_potential.2.2, he]; ring

end ExactFormCompletion
