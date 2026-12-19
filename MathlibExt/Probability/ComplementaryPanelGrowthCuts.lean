/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic

/-!
# Cutoff threshold for identifying an unreported panel-size increase

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan treats independent repetitions. The calibration threshold for
two opposite one-sided unanimity surveys is local.
-/

@[expose] public section

namespace MathlibExt.Probability.ComplementaryPanelGrowthCuts
open Real Set

private theorem chord {t x y z : ℝ} (ht : 1 < t) (hx : 0 ≤ x) (xy : x < y) (yz : y < z) :
    y^t*(z-x) < x^t*(z-y)+z^t*(y-x) := by
  have s := (strictConvexOn_rpow ht).slope_strict_mono_adjacent hx (hx.trans (xy.trans yz).le) xy yz
  have h := (div_lt_div_iff₀ (sub_pos.mpr xy) (sub_pos.mpr yz)).1 s
  linarith only [h]

private theorem root_scale {a b x y : ℝ} {m n : ℕ} (a0 : 0 < a) (b0 : 0 < b)
    (xp : 0 < x) (yp : 0 < y) (nn : 0 < n) (eq : a * x ^ m = b * y ^ n) :
    y=(a/b)^((n:ℝ)⁻¹)*x^((m:ℝ)/n) := by
  have h : (a/b)*x^m=y^n := by field_simp; linarith only [eq]
  have e := congrArg (fun v : ℝ ↦ v^((n:ℝ)⁻¹)) h
  rw [mul_rpow (div_pos a0 b0).le (pow_nonneg xp.le _),←rpow_natCast_mul xp.le,
    ←rpow_natCast,Real.rpow_rpow_inv yp.le (by exact_mod_cast nn.ne')] at e
  simpa only [div_eq_mul_inv] using e.symm

private theorem excludes {m n : ℕ} (mn : n < m) (nn : 0 < n) (x y : Fin 3 → ℝ)
    (inc : StrictMono x) (px : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (py : ∀ i, y i ∈ Ioo (0 : ℝ) 1)
    {a b A B : ℝ} (pa : 0 < a) (pb : 0 < b) (pA : 0 < A) (pB : 0 < B)
    (low : ∀ i, a * x i ^ m = A * y i ^ n) (high : ∀ i, b * (1 - x i) ^ m = B * (1 - y i) ^ n)
        : False := by
  let t : ℝ := (m:ℝ)/n; let L := (a/A)^((n:ℝ)⁻¹); let H := (b/B)^((n:ℝ)⁻¹)
  have t1 : 1<t := (one_lt_div (by exact_mod_cast nn)).2 (by exact_mod_cast mn)
  have posL : 0<L := rpow_pos_of_pos (div_pos pa pA) _
  have posH : 0<H := rpow_pos_of_pos (div_pos pb pB) _
  have fit (i) : L*(x i)^t+H*(1-x i)^t=1 := by
    have u := root_scale pa pA (px i).1 (py i).1 nn (low i)
    have v := root_scale pb pB (sub_pos.mpr (px i).2) (sub_pos.mpr (py i).2) nn (high i)
    change y i=L*(x i)^t at u; change 1-y i=H*(1-x i)^t at v; linarith only [u,v]
  have xy : x 0<x 1 := inc (by decide : (0 : Fin 3)<1)
  have yz : x 1<x 2 := inc (by decide : (1 : Fin 3)<2)
  have l := mul_lt_mul_of_pos_left (chord t1 (px 0).1.le xy yz) posL
  have h := mul_lt_mul_of_pos_left (chord t1 (sub_nonneg.mpr (px 2).2.le)
    (sub_lt_sub_left yz 1) (sub_lt_sub_left xy 1)) posH
  have s0 := congrArg (fun a : ℝ ↦ a*(x 2-x 1)) (fit 0)
  have s1 := congrArg (fun a : ℝ ↦ a*(x 2-x 0)) (fit 1)
  have s2 := congrArg (fun a : ℝ ↦ a*(x 1-x 0)) (fit 2)
  linarith only [l,h,s0,s1,s2]

/-- **Three cutoffs identify a hidden panel-size increase from opposite unanimity ratios.**
Compare two iid panel sizes differing by an unknown positive integer. At a cutoff with
single-draw mass $x$ below it, the all-below probability ratio is $x^m$ and the all-above
ratio is $(1-x)^m$, where $m$ is the size increase. Each arm may have its own unknown
positive gain, common across cutoffs. On three strictly increasing interior cutoffs the
paired readings fix the size increase, both gains and the three single-draw masses.
Neither absolute panel size is reported or asserted identifiable.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan discusses independent repetitions. Calibrating a hidden
increase from two separately scaled unanimity arms is local. -/
theorem identify (m n : ℕ) (pm : 0 < m) (pn : 0 < n) (x y : Fin 3 → ℝ)
    (ix : StrictMono x) (iy : StrictMono y) (px : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (py : ∀ i, y i ∈
        Ioo (0 : ℝ) 1)
    (a b A B : ℝ) (pa : 0 < a) (pb : 0 < b) (pA : 0 < A) (pB : 0 < B)
    (low : ∀ i, a * x i ^ m = A * y i ^ n) (high : ∀ i, b * (1 - x i) ^ m = B * (1 - y i) ^ n) :
    m=n ∧ x=y ∧ a=A ∧ b=B := by
  have eq : m=n := by
    rcases lt_trichotomy m n with h|h|h
    · exact False.elim (excludes h pm y x iy py px pA pB pa pb (fun i ↦ (low i).symm) (fun i ↦
        (high i).symm))
    · exact h
    · exact False.elim (excludes h pn x y ix px py pa pb pA pB low high)
  subst n
  let L := (a/A)^((m:ℝ)⁻¹); let H := (b/B)^((m:ℝ)⁻¹)
  have mm : (m:ℝ)/(m:ℝ)=1 := div_self (by exact_mod_cast pm.ne')
  have u (i) : y i=L*x i := by
    simpa only [mm,rpow_one,L] using root_scale pa pA (px i).1 (py i).1 pm (low i)
  have v (i) : 1-y i=H*(1-x i) := by
    simpa only [mm,rpow_one,H] using root_scale pb pB (sub_pos.mpr (px i).2) (sub_pos.mpr (py
        i).2) pm (high i)
  have prod : (L-H)*(x 1-x 0)=0 := by linarith only [u 0,u 1,v 0,v 1]
  have lh := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr (ix (by
      decide : (0:Fin 3)<1)).ne'))
  have l1 : L=1 := by rw [←lh] at v; linarith only [u 0,v 0]
  have same : y=x := funext (fun i ↦ by simpa [l1] using u i)
  subst y
  exact ⟨rfl,rfl,mul_right_cancel₀ (pow_ne_zero m (px 0).1.ne') (low 0),
    mul_right_cancel₀ (pow_ne_zero m (sub_pos.mpr (px 0).2).ne') (high 0)⟩

/-- **With just two cutoffs every positive size increase fits the same strict pair of readings.**
Supply any positive lower-arm readings $l<L$ and positive upper-arm readings $h>H$.
For each candidate increase $n>0$ there are strictly ordered interior cutoff masses
and positive arm gains producing all four numbers. No special relation between the
two arms is assumed: the ambiguity persists for every data set with those strict orders.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan discusses independent repetitions. The universal two-cutoff
ambiguity is proved here. -/
theorem two (l L h H : ℝ) (pl : 0 < l) (ph : 0 < H) (inc : l < L) (dec : H < h) (n : ℕ) (pn : 0
    < n) :
    ∃ x y a b : ℝ,0<x ∧ x<y ∧ y<1 ∧ 0<a ∧ 0<b ∧
      a*x^n=l ∧ a*y^n=L ∧ b*(1-x)^n=h ∧ b*(1-y)^n=H := by
  let t : ℝ := (n:ℝ)⁻¹; have pt : 0<t := inv_pos.mpr (by exact_mod_cast pn)
  let U := (L/l)^t; let V := (H/h)^t
  have one : 1<U := by
    simpa [U] using rpow_lt_rpow (by norm_num : (0:ℝ)≤1) ((one_lt_div pl).2 inc) pt
  have hh := ph.trans dec
  have less : V<1 := by simpa [V] using rpow_lt_rpow (div_pos ph hh).le ((div_lt_one hh).2 dec) pt
  have pv : 0<V := rpow_pos_of_pos (div_pos ph hh) _
  let x := (1-V)/(U-V); let y := U*x; have den : 0<U-V := by linarith
  have xp : 0<x := div_pos (by linarith) den
  have x1 : x<1 := (div_lt_one den).2 (by linarith)
  have rel : 1-y=V*(1-x) := by dsimp [x,y]; field_simp; ring
  have y1 : y<1 := by linarith [mul_pos pv (sub_pos.mpr x1)]
  have un : U^n=L/l := by
    rw [←rpow_natCast]
    exact rpow_inv_rpow (div_pos (pl.trans inc) pl).le (by exact_mod_cast pn.ne')
  have vn : V^n=H/h := by
    rw [←rpow_natCast]
    exact rpow_inv_rpow (div_pos ph hh).le (by exact_mod_cast pn.ne')
  have xy : x < y := by
    dsimp [y]; nlinarith [mul_pos (sub_pos.mpr one) xp]
  refine ⟨x,y,l/x^n,h/(1-x)^n,xp,xy,y1,by positivity,by positivity,?_,?_,?_,?_⟩
  · field_simp
  · dsimp only [y]; rw [mul_pow,un]; field_simp
  · field_simp
  · rw [rel,mul_pow,vn]; field_simp

end MathlibExt.Probability.ComplementaryPanelGrowthCuts
