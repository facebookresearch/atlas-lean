/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib

/-! # A sharp two-parameter quotient of sieve profile integrals -/

namespace MetaMathlibExt
open Polynomial Real Finset
private noncomputable def poly (u v : ℝ) : ℝ[X] :=
  C (u / 720) * X ^ 6 + C (v / 2520) * X ^ 7

private theorem d5 (u v x : ℝ) : (((derivative^[5]) (poly u v)).eval x) = u * x + v * x ^ 2 := by
  norm_num [poly, Function.iterate_succ_apply', derivative_add, derivative_C_mul,
    derivative_pow];
  ring

private theorem d6 (u v x : ℝ) : (((derivative^[6]) (poly u v)).eval x) = u + 2 * v * x := by
  norm_num [poly, Function.iterate_succ_apply', derivative_add, derivative_C_mul,
    derivative_pow];
  ring

private noncomputable def nr (u v : ℝ) :=
  u ^ 2 / 2520 + 2 * u * v / 6720 + v ^ 2 / 15120

private noncomputable def dn (u v : ℝ) :=
  u ^ 2 / 720 + 2 * u * v / 2520 + v ^ 2 / 5040

private noncomputable def antiNI (u v : ℝ) : ℝ[X] :=
  C (((1 : ℝ) * (u ^ 2) + (1 : ℝ) * (2 * u * v) + (1 : ℝ) * (v ^ 2)) / 120) * X ^ 5 +
          C (((-2 : ℝ) * (u ^ 2) + (-3 : ℝ) * (2 * u * v) + (-4 : ℝ) * (v ^ 2)) / 144) *
            X ^ 6 +
        C (((1 : ℝ) * (u ^ 2) + (3 : ℝ) * (2 * u * v) + (6 : ℝ) * (v ^ 2)) / 168) * X ^ 7 +
      C (((-1 : ℝ) * (2 * u * v) + (-4 : ℝ) * (v ^ 2)) / 192) * X ^ 8 +
    C (((1 : ℝ) * (v ^ 2)) / 216) * X ^ 9

private theorem intNI (u v : ℝ) :
    (∫ y in (0 : ℝ)..1, y ^ 4 * (u * (1 - y) + v * (1 - y) ^ 2) ^ 2 / 24) = nr u v := by
  let g := antiNI u v
  have deriv (y : ℝ) :
    HasDerivAt (fun t ↦ g.eval t) (y ^ 4 * (u * (1 - y) + v * (1 - y) ^ 2) ^ 2 / 24) y := by
    convert g.hasDerivAt y using 1;
    norm_num [g, antiNI, derivative_add, derivative_C_mul, derivative_pow]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ g.eval t)
      (fun y _ ↦ deriv y) (Continuous.intervalIntegrable (by
  fun_prop) _ _)]
  norm_num [g, antiNI, nr]; ring

private noncomputable def antiDI (u v : ℝ) : ℝ[X] :=
  C (((1 : ℝ) * (u ^ 2) + (1 : ℝ) * (4 * u * v) + (1 : ℝ) * (4 * v ^ 2)) / 720) * X ^ 6 +
      C (((-1 : ℝ) * (4 * u * v) + (-2 : ℝ) * (4 * v ^ 2)) / 840) * X ^ 7 +
    C (((1 : ℝ) * (4 * v ^ 2)) / 960) * X ^ 8

private theorem intDI (u v : ℝ) :
    (∫ y in (0 : ℝ)..1, y ^ 5 * (u + 2 * v * (1 - y)) ^ 2 / 120) = dn u v := by
  let g := antiDI u v
  have deriv (y : ℝ) :
    HasDerivAt (fun t ↦ g.eval t) (y ^ 5 * (u + 2 * v * (1 - y)) ^ 2 / 120) y := by
    convert g.hasDerivAt y using 1;
    norm_num [g, antiDI, derivative_add, derivative_C_mul, derivative_pow]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ g.eval t)
      (fun y _ ↦ deriv y) (Continuous.intervalIntegrable (by
  fun_prop) _ _)]
  norm_num [g, antiDI, dn]; ring

private noncomputable def hi : ℝ :=
  (8 + √19) / 36

private noncomputable def lo : ℝ :=
  (8 - √19) / 36

private noncomputable def f (r : ℝ) :=
  r / 720 - 1 / 2520

private noncomputable def g (r : ℝ) :=
  r / 2520 - 1 / 6720

private noncomputable def h (r : ℝ) :=
  r / 5040 - 1 / 15120

private noncomputable def ratio (u v : ℝ) :=
  nr u v / dn u v

private theorem det (r : ℝ) (hr : 144 * r ^ 2 - 64 * r + 5 = 0) : f r * h r = (g r) ^ 2 := by
  unfold f g h; linear_combination hr / 1219276800

private theorem identity (r u v : ℝ) (hr : 144 * r ^ 2 - 64 * r + 5 = 0) :
    f r * (r * dn u v - nr u v) = (f r * u + g r * v) ^ 2 := by
  calc
    _ = f r * (f r * u ^ 2 + 2 * g r * u * v + h r * v ^ 2) := by unfold f g h dn nr; ring
    _ = _ := by linear_combination v ^ 2 * det r hr

private theorem constants :
    144 * hi ^ 2 - 64 * hi + 5 = 0 ∧ 144 * lo ^ 2 - 64 * lo + 5 = 0 ∧ 0 < f hi ∧ f lo < 0 := by
  have e := Real.sq_sqrt (by
  norm_num : (0 : ℝ) ≤ 19)
  have l : 4 < √(19 : ℝ) := by nlinarith [sqrt_nonneg (19 : ℝ)]
  unfold lo hi f; constructor; · nlinarith
  constructor; · nlinarith
  constructor <;> linarith

private theorem positive {u v : ℝ} (nz : u ≠ 0 ∨ v ≠ 0) : 0 < dn u v := by
  have e : dn u v = (7 * u + 2 * v) ^ 2 / 35280 + v ^ 2 / 11760 := by unfold dn; ring
  rw [e]; by_cases vv : v = 0
  · subst v; have un : u ≠ 0 := nz.resolve_right (by simp); nlinarith [sq_pos_of_ne_zero un]
  · nlinarith [sq_nonneg (7 * u + 2 * v), sq_pos_of_ne_zero vv]

private theorem bound (u v : ℝ) (nz : u ≠ 0 ∨ v ≠ 0) : lo ≤ ratio u v ∧ ratio u v ≤ hi := by
  have q := positive nz; obtain ⟨hu, hl, pu, pl⟩ := constants; unfold ratio;
  rw [le_div_iff₀ q, div_le_iff₀ q]; constructor
  · have e := identity lo u v hl; by_contra! bad;
    have := mul_neg_of_neg_of_pos pl (sub_pos.mpr bad);
    nlinarith [sq_nonneg (f lo * u + g lo * v)]
  · have e := identity hi u v hu; by_contra! bad;
    have := mul_neg_of_pos_of_neg pu (sub_neg.mpr bad);
    nlinarith [sq_nonneg (f hi * u + g hi * v)]

private theorem equality (r u v : ℝ) (hr : 144 * r ^ 2 - 64 * r + 5 = 0) (nz : f r ≠ 0)
    (z : u ≠ 0 ∨ v ≠ 0) : ratio u v = r ↔ f r * u + g r * v = 0 ∧ g r * u + h r * v = 0 := by
  have id := identity r u v hr; have dt := det r hr; unfold ratio;
  rw [div_eq_iff (positive z).ne']; constructor
  · intro e;
    have fir : f r * u + g r * v = 0 := by
      rw [e, sub_self, mul_zero] at id
      exact sq_eq_zero_iff.mp id.symm
    refine ⟨fir, ?_⟩;
    apply
      (mul_eq_zero.mp
            (show f r * (g r * u + h r * v) = 0 by
              linear_combination g r * fir + v * dt)).resolve_left
        nz
  · rintro ⟨a, b⟩; simp only [f, g, h] at a b; unfold nr dn; linear_combination -u * a - v * b

private theorem attained (r : ℝ) (hr : 144 * r ^ 2 - 64 * r + 5 = 0) (nz : f r ≠ 0) :
    ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ ratio u v = r := by
  refine ⟨-(g r), f r, Or.inr nz, (equality _ _ _ hr nz (Or.inr nz)).mpr ⟨by ring, ?_⟩⟩;
  linear_combination det r hr

private noncomputable def N (u v : ℝ) :=
  ∫ y in (0 : ℝ)..1, y ^ 4 * ((((derivative^[5]) (poly u v)).eval (1 - y)) ^ 2) / 24

private noncomputable def D (u v : ℝ) :=
  ∫ y in (0 : ℝ)..1, y ^ 5 * ((((derivative^[6]) (poly u v)).eval (1 - y)) ^ 2) / 120

private theorem nEq (u v : ℝ) : N u v = nr u v := by unfold N; simp only [d5]; exact intNI u v

private theorem dEq (u v : ℝ) : D u v = dn u v := by unfold D; simp only [d6]; exact intDI u v

/-- **A sharp ratio for two sixth-order sieve profiles**

For $P(x)=ux^6/720+vx^7/2520$ we have $P^{(5)}=ux+vx^2$ and $P^{(6)}=u+2vx$.
Put $N=\int_0^1 y^4 P^{(5)}(1-y)^2/24\,dy$ and $D=\int_0^1 y^5 P^{(6)}(1-y)^2/120\,dy$.
Then $N=u^2/2520+2uv/6720+v^2/15120$ and $D=u^2/720+2uv/2520+v^2/5040$.
For $(u,v)\ne(0,0)$ the denominator is positive. The least and greatest ratios are
$(8-\sqrt{19})/36$ and $(8+\sqrt{19})/36$, the roots of $144r^2-64r+5=0$.
At either endpoint put $a=r/720-1/2520$, $b=r/2520-1/6720$ and $c=r/5040-1/15120$.
Equality holds exactly when $au+bv=bu+cv=0$; $(-b,a)$ attains it. At $(2,13)$ the
ratio is $310/903>1/3$. This is an extremum over the two-parameter polynomial family,
not a bound for all sieve profiles or a distribution result for primes.

Source: K. Soundararajan, [Small gaps between prime numbers: The work of Goldston–Pintz–Yıldırım](https://arxiv.org/pdf/math/0605696#page=13),
pp. 13–14, formula (12) and the polynomial choices. The extremal calculation takes
only the ratio of its two integrals, without the logarithmic scale factor. -/
public theorem sharp_ratio_for_two_sixth_order_sieve_profiles :
    let P (u v : ℝ) : ℝ[X] := C (u / 720) * X ^ 6 + C (v / 2520) * X ^ 7
    let n (u v : ℝ) :=
      ∫ y in (0 : ℝ)..1, y ^ 4 * ((((derivative^[5]) (P u v)).eval (1 - y)) ^ 2) / 24
    let d (u v : ℝ) :=
      ∫ y in (0 : ℝ)..1, y ^ 5 * ((((derivative^[6]) (P u v)).eval (1 - y)) ^ 2) / 120
    let l : ℝ := (8 - √19) / 36;
    let h : ℝ := (8 + √19) / 36
    let A (r : ℝ) := r / 720 - 1 / 2520;
    let B (r : ℝ) := r / 2520 - 1 / 6720;
    let c0 (r : ℝ) := r / 5040 - 1 / 15120
    (∀ u v x : ℝ,
        (((derivative^[5]) (P u v)).eval x) = u * x + v * x ^ 2 ∧
          (((derivative^[6]) (P u v)).eval x) = u + 2 * v * x) ∧
      (∀ u v : ℝ,
          n u v = u ^ 2 / 2520 + 2 * u * v / 6720 + v ^ 2 / 15120 ∧
            d u v = u ^ 2 / 720 + 2 * u * v / 2520 + v ^ 2 / 5040) ∧
        (∀ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) → 0 < d u v ∧ l ≤ n u v / d u v ∧ n u v / d u v ≤ h) ∧
          (∀ r ∈ ({ l, h } : Finset ℝ),
              144 * r ^ 2 - 64 * r + 5 = 0 ∧
                (A r ≠ 0 ∧ n (-(B r)) (A r) / d (-(B r)) (A r) = r) ∧
                  ∀ u v : ℝ,
                    (u ≠ 0 ∨ v ≠ 0) →
                      (n u v / d u v = r ↔ A r * u + B r * v = 0 ∧ B r * u + c0 r * v = 0)) ∧
            n 2 13 / d 2 13 = 310 / 903 ∧ 1 / 3 < (310 / 903 : ℝ) := by
  intro poly n d l h a b c; have en : n = nr := funext fun u ↦ funext (nEq u);
  have ed : d = dn := funext fun u ↦ funext (dEq u)
  rw [en, ed];
  refine
    ⟨fun u v x ↦ ⟨d5 _ _ _, d6 _ _ _⟩, fun _ _ ↦ ⟨rfl, rfl⟩, fun u v z ↦
      ⟨positive z, bound u v z⟩, ?_, ?_, by norm_num⟩
  · intro r hr;
    have rr : 144 * r ^ 2 - 64 * r + 5 = 0 ∧ f r ≠ 0 := by
      rcases Finset.mem_insert.mp hr with e | e
      · subst r; exact ⟨constants.2.1, constants.2.2.2.ne⟩
      · obtain rfl := Finset.mem_singleton.mp e; exact ⟨constants.1, constants.2.2.1.ne'⟩
    change
      144 * r ^ 2 - 64 * r + 5 = 0 ∧
        (f r ≠ 0 ∧ ratio (-(g r)) (f r) = r) ∧
          ∀ u v,
            (u ≠ 0 ∨ v ≠ 0) →
              (ratio u v = r ↔ f r * u + g r * v = 0 ∧ g r * u + MetaMathlibExt.h r * v = 0)
    refine
      ⟨rr.1, ⟨rr.2, (equality r _ _ rr.1 rr.2 (Or.inr rr.2)).mpr ⟨by ring, ?_⟩⟩, fun u v z ↦
        equality r u v rr.1 rr.2 z⟩
    linear_combination det r rr.1
  · norm_num [nr, dn]

end MetaMathlibExt
