/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.Numerical.QuadratureRule

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Error of Simpson's rule

Simpson's rule approximates $\int_a^b f(x)\,dx$ by
$\frac{b - a}{6}\bigl(f(a) + 4 f(c) + f(b)\bigr)$, where $c = (a + b)/2$ is the midpoint of
$[a, b]$. For $a < b$ and $f$ with four continuous derivatives on $[a, b]$, its error is
$-\frac{1}{90}\bigl(\frac{b - a}{2}\bigr)^5 f^{(4)}(\xi)$ for some $\xi$ strictly between $a$ and
$b$, and the rule is exact for polynomials of degree at most $3$.

## Main definitions

* `MetaMathlibExt.QuadratureRule.simpson`: Simpson's rule on $[a, b]$, as a quadrature rule with
  three nodes.

## Main statements

* `MetaMathlibExt.QuadratureRule.simpson_eval`: Simpson's rule gives
  $\frac{b - a}{6}\bigl(f(a) + 4 f((a + b)/2) + f(b)\bigr)$.
* `MetaMathlibExt.exists_integral_sub_simpson_eq`: the error formula.
* `MetaMathlibExt.QuadratureRule.simpson_exactUpTo_three`: Simpson's rule integrates every
  polynomial of degree at most $3$ exactly.

## Implementation notes

The fourth derivative is `iteratedDeriv 4 f`; at the interior point $\xi$ it is the fourth
derivative of $f$. With $c = (a + b)/2$ and $h = (b - a)/2$, the proof considers the error on
$[c - t, c + t]$,
$\Phi(t) = \int_{c - t}^{c + t} f - \frac{t}{3}\bigl(f(c - t) + 4 f(c) + f(c + t)\bigr)$. Here
$\Phi$, $\Phi'$ and $\Phi''$ vanish at $0$, and
$\Phi'''(t) = -\frac{t}{3}\bigl(f'''(c + t) - f'''(c - t)\bigr)$. Rolle's theorem, applied three
times to $\Phi(t) - \frac{\Phi(h)}{h^5} t^5$, and then the mean value theorem for $f'''$ give the
formula. The source argues instead with the cubic that interpolates $f$ at $a$, $c$ and $b$ and
$f'$ at $c$, the mean value theorem for integrals and the error of Hermite interpolation.
Exactness is stated for the constant weight $1$, that is, for the ordinary integral, and is proved
from the moments of orders $0$ to $3$.

## References

* [D. Levy, *Introduction to Numerical Analysis* (§6.4.2, §6.5.1, pp. 115–117)][levy2021numerical]
-/

@[expose] public section

open Set Filter Topology intervalIntegral MeasureTheory
open scoped Interval

namespace MetaMathlibExt

/-- **Error of Simpson's rule.** Let $a < b$ and let $f$ have four continuous derivatives on
$[a, b]$. Then for some $\xi$ with $a < \xi < b$,

$$\int_a^b f(x)\,dx - \frac{b - a}{6}\Bigl(f(a) + 4 f\Bigl(\frac{a + b}{2}\Bigr) + f(b)\Bigr)
= -\frac{1}{90}\Bigl(\frac{b - a}{2}\Bigr)^5 f^{(4)}(\xi).$$

Source: [D. Levy, *Introduction to Numerical Analysis* (§6.4.2, (6.20), p. 115, and §6.5.1,
(6.24), p. 117)][levy2021numerical]. -/
theorem exists_integral_sub_simpson_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 4 f (Icc a b)) :
    ∃ ξ ∈ Ioo a b, (∫ x in a..b, f x) - (b - a) / 6 * (f a + 4 * f ((a + b) / 2) + f b) =
      -(1 / 90) * ((b - a) / 2) ^ 5 * iteratedDeriv 4 f ξ := by
  set c := (a + b) / 2 with hc
  set h := (b - a) / 2 with hh
  have hh0 : 0 < h := by simp only [hh]; linarith
  have ha : a = c - h := by simp only [hc, hh]; ring
  have hb : b = c + h := by simp only [hc, hh]; ring
  -- The derivatives of orders `1` to `4` on the open interval.
  have hfo : ContDiffOn ℝ (3 + 1) f (Ioo a b) := hf.mono Ioo_subset_Icc_self
  obtain ⟨d0, -, h3⟩ := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).1 hfo
  have h3' : ContDiffOn ℝ (2 + 1) (deriv f) (Ioo a b) := h3
  obtain ⟨d1, -, h2⟩ := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).1 h3'
  have h2' : ContDiffOn ℝ (1 + 1) (deriv (deriv f)) (Ioo a b) := h2
  obtain ⟨d2, -, h1⟩ := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).1 h2'
  have d3 : DifferentiableOn ℝ (deriv (deriv (deriv f))) (Ioo a b) :=
    h1.differentiableOn one_ne_zero
  have D : ∀ {g : ℝ → ℝ}, DifferentiableOn ℝ g (Ioo a b) →
      ∀ y ∈ Ioo a b, HasDerivAt g (deriv g y) y := fun hg y hy =>
    ((hg y hy).differentiableAt (isOpen_Ioo.mem_nhds hy)).hasDerivAt
  have D0 := D d0
  have D1 := D d1
  have D2 := D d2
  have D3 := D d3
  set f1 := deriv f with hf1
  set f2 := deriv f1 with hf2
  set f3 := deriv f2 with hf3
  set f4 := deriv f3 with hf4
  -- A primitive of `f`.
  have C0 : ContinuousOn f (Icc a b) := hf.continuousOn
  have hint : IntervalIntegrable f volume a b := C0.intervalIntegrable_of_Icc hab.le
  have hcmem : c ∈ [[a, b]] := by
    rw [uIcc_of_le hab.le]; exact ⟨by linarith, by linarith⟩
  set G : ℝ → ℝ := fun u => ∫ x in c..u, f x with hG
  have hGc : ContinuousOn G (Icc a b) := by
    have := continuousOn_primitive_interval' hint hcmem
    rwa [uIcc_of_le hab.le] at this
  have hGd : ∀ u ∈ Ioo a b, HasDerivAt G (f u) u := by
    intro u hu
    have humem : u ∈ [[a, b]] := by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hu
    exact integral_hasDerivAt_right (hint.mono_set (uIcc_subset_uIcc hcmem humem))
      ((C0.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu)
      (D0 u hu).continuousAt
  -- The error on `[c - t, c + t]` and its first three derivatives.
  set Φ : ℝ → ℝ := fun t => G (c + t) - G (c - t) - t / 3 * (f (c - t) + 4 * f c + f (c + t))
    with hΦ
  set Φ1 : ℝ → ℝ := fun t =>
    2 / 3 * (f (c + t) + f (c - t)) - 4 / 3 * f c - t / 3 * (f1 (c + t) - f1 (c - t)) with hΦ1
  set Φ2 : ℝ → ℝ := fun t =>
    1 / 3 * (f1 (c + t) - f1 (c - t)) - t / 3 * (f2 (c + t) + f2 (c - t)) with hΦ2
  set Φ3 : ℝ → ℝ := fun t => -(t / 3) * (f3 (c + t) - f3 (c - t)) with hΦ3
  have mem_p : ∀ t ∈ Ioo (-h) h, c + t ∈ Ioo a b := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have mem_m : ∀ t ∈ Ioo (-h) h, c - t ∈ Ioo a b := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hdiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t / 3) (1 / 3) t := fun t =>
    (hasDerivAt_id' t).div_const 3
  have dΦ : ∀ t ∈ Ioo (-h) h, HasDerivAt Φ (Φ1 t) t := by
    intro t ht
    have p := mem_p t ht
    have m := mem_m t ht
    have e := ((((hGd _ p).comp_const_add c t).sub ((hGd _ m).comp_const_sub c t)).sub
      ((hdiv t).mul ((((D0 _ m).comp_const_sub c t).add_const (4 * f c)).add
        ((D0 _ p).comp_const_add c t))))
    exact e.congr_deriv (by simp only [hΦ1, Pi.add_apply]; ring)
  have dΦ1 : ∀ t ∈ Ioo (-h) h, HasDerivAt Φ1 (Φ2 t) t := by
    intro t ht
    have p := mem_p t ht
    have m := mem_m t ht
    have e := ((((((D0 _ p).comp_const_add c t).add ((D0 _ m).comp_const_sub c t)).const_mul
      (2 / 3)).sub_const (4 / 3 * f c)).sub ((hdiv t).mul (((D1 _ p).comp_const_add c t).sub
        ((D1 _ m).comp_const_sub c t))))
    exact e.congr_deriv (by simp only [hΦ2, Pi.sub_apply]; ring)
  have dΦ2 : ∀ t ∈ Ioo (-h) h, HasDerivAt Φ2 (Φ3 t) t := by
    intro t ht
    have p := mem_p t ht
    have m := mem_m t ht
    have e := (((((D1 _ p).comp_const_add c t).sub ((D1 _ m).comp_const_sub c t)).const_mul
      (1 / 3)).sub ((hdiv t).mul (((D2 _ p).comp_const_add c t).add
        ((D2 _ m).comp_const_sub c t))))
    exact e.congr_deriv (by simp only [hΦ3, Pi.add_apply]; ring)
  -- Rolle's theorem, three times, for `Φ t - K t ^ 5`.
  set K := Φ h / h ^ 5 with hK
  have hh5 : h ^ 5 ≠ 0 := pow_ne_zero 5 hh0.ne'
  have hΦ0 : Φ 0 = 0 := by simp [hΦ]
  have hΦ10 : Φ1 0 = 0 := by simp only [hΦ1]; ring_nf
  have hΦ20 : Φ2 0 = 0 := by simp only [hΦ2]; ring_nf
  have hΦcont : ContinuousOn Φ (Icc 0 h) := by
    have m1 : MapsTo (fun t => c + t) (Icc 0 h) (Icc a b) := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have m2 : MapsTo (fun t => c - t) (Icc 0 h) (Icc a b) := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ((hGc.comp (by fun_prop) m1).sub (hGc.comp (by fun_prop) m2)).sub
      ((continuousOn_id.div_const 3).mul (((C0.comp (by fun_prop) m2).add continuousOn_const).add
        (C0.comp (by fun_prop) m1)))
  have hψ : ∀ t ∈ Ioo 0 h, HasDerivAt (fun t => Φ t - K * t ^ 5) (Φ1 t - 5 * K * t ^ 4) t := by
    intro t ht
    have e := (dΦ t ⟨by linarith [ht.1], ht.2⟩).sub ((hasDerivAt_pow 5 t).const_mul K)
    exact e.congr_deriv (by push_cast; ring)
  obtain ⟨t1, ht1, ht1_eq⟩ := exists_hasDerivAt_eq_zero (f := fun t => Φ t - K * t ^ 5) hh0
    (hΦcont.sub (by fun_prop))
    (by show Φ 0 - K * 0 ^ 5 = Φ h - K * h ^ 5
        rw [hΦ0, hK, div_mul_cancel₀ _ hh5]; ring) hψ
  have sub1 : ∀ t ∈ Icc 0 t1, t ∈ Ioo (-h) h := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2, ht1.2]⟩
  have hψ1 : ∀ t ∈ Icc 0 t1, HasDerivAt (fun t => Φ1 t - 5 * K * t ^ 4)
      (Φ2 t - 20 * K * t ^ 3) t := by
    intro t ht
    have e := (dΦ1 t (sub1 t ht)).sub ((hasDerivAt_pow 4 t).const_mul (5 * K))
    exact e.congr_deriv (by push_cast; ring)
  obtain ⟨t2, ht2, ht2_eq⟩ := exists_hasDerivAt_eq_zero (f := fun t => Φ1 t - 5 * K * t ^ 4)
    ht1.1 (fun t ht => (hψ1 t ht).continuousAt.continuousWithinAt)
    (by show Φ1 0 - 5 * K * 0 ^ 4 = Φ1 t1 - 5 * K * t1 ^ 4
        rw [hΦ10]; linear_combination -ht1_eq)
    (fun t ht => hψ1 t (Ioo_subset_Icc_self ht))
  have sub2 : ∀ t ∈ Icc 0 t2, t ∈ Ioo (-h) h := fun t ht =>
    sub1 t ⟨ht.1, by linarith [ht.2, ht2.2]⟩
  have hψ2 : ∀ t ∈ Icc 0 t2, HasDerivAt (fun t => Φ2 t - 20 * K * t ^ 3)
      (Φ3 t - 60 * K * t ^ 2) t := by
    intro t ht
    have e := (dΦ2 t (sub2 t ht)).sub ((hasDerivAt_pow 3 t).const_mul (20 * K))
    exact e.congr_deriv (by push_cast; ring)
  obtain ⟨t3, ht3, ht3_eq⟩ := exists_hasDerivAt_eq_zero (f := fun t => Φ2 t - 20 * K * t ^ 3)
    ht2.1 (fun t ht => (hψ2 t ht).continuousAt.continuousWithinAt)
    (by show Φ2 0 - 20 * K * 0 ^ 3 = Φ2 t2 - 20 * K * t2 ^ 3
        rw [hΦ20]; linear_combination -ht2_eq)
    (fun t ht => hψ2 t (Ioo_subset_Icc_self ht))
  -- The mean value theorem for the third derivative.
  have t3pos : 0 < t3 := ht3.1
  have sub3 : ∀ y ∈ Icc (c - t3) (c + t3), y ∈ Ioo a b := fun y hy =>
    ⟨by linarith [hy.1, ht3.2, ht2.2, ht1.2], by linarith [hy.2, ht3.2, ht2.2, ht1.2]⟩
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope f3 f4 (by linarith : c - t3 < c + t3)
    (fun y hy => (D3 y (sub3 y hy)).continuousAt.continuousWithinAt)
    (fun y hy => D3 y (sub3 y (Ioo_subset_Icc_self hy)))
  refine ⟨ξ, sub3 ξ (Ioo_subset_Icc_self hξ), ?_⟩
  have hΦh : Φ h = (∫ x in a..b, f x) - (b - a) / 6 * (f a + 4 * f ((a + b) / 2) + f b) := by
    simp only [hΦ, hG]
    rw [← hb, ← ha, integral_interval_sub_left (hint.mono_set (uIcc_subset_uIcc hcmem (by
      rw [uIcc_of_le hab.le]; exact ⟨hab.le, le_rfl⟩)))
      (hint.mono_set (uIcc_subset_uIcc hcmem (by rw [uIcc_of_le hab.le]; exact ⟨le_rfl, hab.le⟩)))]
    simp only [hh, hc]
    ring
  rw [← hΦh, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  -- `Φ3 t3 = 60 K t3 ^ 2` and `f3 (c + t3) - f3 (c - t3) = 2 t3 f4 ξ` determine `K`.
  have e3 : -(t3 / 3) * (f3 (c + t3) - f3 (c - t3)) = 60 * K * t3 ^ 2 := by
    have := ht3_eq
    simp only [hΦ3] at this
    linear_combination this
  have hslope : f3 (c + t3) - f3 (c - t3) = 2 * t3 * f4 ξ := by
    have ht3ne : t3 ≠ 0 := t3pos.ne'
    rw [hξ_eq, show c + t3 - (c - t3) = 2 * t3 by ring]
    field_simp
  rw [hslope] at e3
  have hK' : K = -(1 / 90) * f4 ξ := by
    have ht3sq : t3 ^ 2 ≠ 0 := pow_ne_zero 2 t3pos.ne'
    apply mul_right_cancel₀ ht3sq
    linear_combination (-1 / 60 : ℝ) * e3
  have hΦK : Φ h = K * h ^ 5 := by
    simp only [hK]; field_simp
  rw [hΦK, hK']
  ring

namespace QuadratureRule

variable {a b : ℝ}

/-- **Simpson's rule.** For $a \le b$, Simpson's rule on $[a, b]$ is the quadrature rule with the
nodes $a$, $\frac{a + b}{2}$ and $b$ and the coefficients $\frac{b - a}{6}$,
$\frac{4 (b - a)}{6}$ and $\frac{b - a}{6}$: it approximates $\int_a^b f(x)\,dx$ by
$\frac{b - a}{6}\bigl(f(a) + 4 f\bigl(\frac{a + b}{2}\bigr) + f(b)\bigr)$.

Source: [D. Levy, *Introduction to Numerical Analysis* (§6.4.2, (6.20), p. 115)][levy2021numerical],
for an interval $[a, b]$. -/
noncomputable def simpson (hab : a ≤ b) : QuadratureRule a b 3 where
  node := ![a, (a + b) / 2, b]
  node_mem i := by
    fin_cases i
    · exact ⟨le_rfl, hab⟩
    · exact ⟨by simp; linarith, by simp; linarith⟩
    · exact ⟨hab, le_rfl⟩
  coeff := ![(b - a) / 6, 4 * (b - a) / 6, (b - a) / 6]

/-- **The value of Simpson's rule.** For $a \le b$ and every real function $f$, Simpson's rule on
$[a, b]$ gives $\frac{b - a}{6}\bigl(f(a) + 4 f\bigl(\frac{a + b}{2}\bigr) + f(b)\bigr)$.

Source: [D. Levy, *Introduction to Numerical Analysis* (§6.4.2, (6.20), p. 115)][levy2021numerical],
for an interval $[a, b]$. -/
theorem simpson_eval (hab : a ≤ b) (f : ℝ → ℝ) :
    (simpson hab).eval f = (b - a) / 6 * (f a + 4 * f ((a + b) / 2) + f b) := by
  simp only [eval, simpson, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **Simpson's rule is exact for polynomials of degree at most three.** For $a < b$ and every real
polynomial $p$ of degree at most $3$, Simpson's rule on $[a, b]$ gives $\int_a^b p(x)\,dx$
exactly.

Source: [D. Levy, *Introduction to Numerical Analysis* (§6.5.1, p. 117)][levy2021numerical]. -/
theorem simpson_exactUpTo_three (hab : a < b) :
    (simpson hab.le).ExactUpTo (QuadratureWeight.one hab) 3 := by
  rw [exactUpTo_iff_moments]
  intro k hk
  rw [simpson_eval, QuadratureWeight.weightedIntegral_eq_setIntegral _ _ (fun _ => 1)
    (fun _ => rfl)]
  simp only [mul_one]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le, integral_pow]
  interval_cases k <;> ring

end QuadratureRule

end MetaMathlibExt
