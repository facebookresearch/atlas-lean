/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

private theorem gridTel (N : ℕ) (f g : ℝ → ℝ) (step : ∀ x, g (x + 2) - g x = f x) :
    ∑ i∈range N,f (2*(i:ℝ)+1-N)=g (1+N)-g (1-N) := by
  have aux k : ∑ i∈range k,f (2*(i:ℝ)+1-N)=g (2*(k:ℝ)+1-N)-g (1-N) := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih,←step]; push_cast
                   rw [show 2*((k:ℝ)+1)+1-N=2*k+1-N+2 by ring]; ring
  simpa only [show 2*(N:ℝ)+1-N=1+N by ring] using aux N

private theorem gridShape : StrictAntiOn (fun x : ℝ => (x^3-1)^2/(x^2-1)^3) (Ioi 1) := by
  let f := fun x : ℝ => (x^3-1)^2/(x^2-1)^3
  have df x (h : 1<x) : HasDerivAt f (-6*x*(x-1)*(x^3-1)/(x^2-1)^4) x := by
    have sq : 0<x^2-1 := by nlinarith only [mul_pos (sub_pos.mpr h) (by linarith : 0<x+1)]
    convert (((hasDerivAt_pow 3 x).sub_const 1).pow 2).div
      (((hasDerivAt_pow 2 x).sub_const 1).pow 3) (pow_ne_zero _ sq.ne') using 1
    dsimp; field_simp [sq.ne']; ring
  apply strictAntiOn_of_deriv_neg (convex_Ioi 1)
    (fun x hx => (df x hx).continuousAt.continuousWithinAt)
  intro x hx; rw [interior_Ioi] at hx; rw [(df x hx).deriv]
  have px : 0<x := lt_trans zero_lt_one hx; have more : 1<x^3 := one_lt_pow₀ hx (by decide)
  have sq : 0<x^2-1 := sub_pos.mpr (one_lt_pow₀ hx (by decide))
  apply div_neg_of_neg_of_pos _ (pow_pos sq _)
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) px)
    (sub_pos.mpr hx)) (sub_pos.mpr more)

/-- **Fourth and sixth cumulants identify a uniform grid underneath Gaussian jitter.**
Take at least three equally likely sites, centered at $m$ and spaced by $2d>0$. Add
independent centered Gaussian noise of variance $v$. The conditional even moments use
the Gaussian moments $v,3v^2,15v^3$. Two such models with equal means and second, fourth
and sixth centered moments must agree in level count, spacing, center and variance.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, gives the standard Gaussian density.
Identification of a discrete uniform signal with at least three levels through Gaussian jitter
is proved here. -/
theorem uniform_grid_jitter_cumulants (N M : ℕ) (hn : 3 ≤ N) (hm : 3 ≤ M)
    (d e m n v w : ℝ) (pd : 0 < d) (pe : 0 < e) :
    let S := fun (N j : ℕ) => (∑ i∈range N,(2*(i:ℝ)+1-N)^j)/(N:ℝ)
    let obs := fun N d m v => let a := d^2*S N 2; let b := d^4*S N 4; let c := d^6*S N 6
      (m,a+v,b+6*a*v+3*v^2,c+15*b*v+45*a*v^2+15*v^3)
    obs N d m v=obs M e n w ↔ N=M ∧ d=e ∧ m=n ∧ v=w := by
  intro S obs
  have sums (k : ℕ) (hk : 0<k) : S k 2=((k:ℝ)^2-1)/3 ∧
      S k 4=(3*(k:ℝ)^4-10*k^2+7)/15 ∧ S k 6=(3*(k:ℝ)^6-21*k^4+49*k^2-31)/21 := by
    have pos : 0<(k:ℝ) := by exact_mod_cast hk
    have one := gridTel k (fun x => x^2) (fun x => x^3/6-x^2/2+x/3) (by intro x; ring)
    have two := gridTel k (fun x => x^4) (fun x => x^5/10-x^4/2+2*x^3/3-4*x/15) (by intro x; ring)
    have three := gridTel k (fun x => x^6) (fun x => x^7/14-x^6/2+x^5-4*x^3/3+16*x/21)
      (by intro x; ring)
    dsimp only [S]; rw [one,two,three]; refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring
  have kn := sums N (by omega); have km := sums M (by omega)
  have npos : 1<(N:ℝ) := by exact_mod_cast (show 1<N by omega)
  have mpos : 1<(M:ℝ) := by exact_mod_cast (show 1<M by omega)
  constructor
  · intro h; dsimp only [obs] at h; simp only [Prod.mk.injEq] at h; obtain ⟨mn,a,b,c⟩ := h
    let A := d^2*S N 2+v; let B := d^4*S N 4+6*(d^2*S N 2)*v+3*v^2
    let X := e^2*S M 2+w; let Y := e^4*S M 4+6*(e^2*S M 2)*w+3*w^2
    have c4 : B-3*A^2=Y-3*X^2 := by change A=X at a; change B=Y at b; rw [a,b]
    have c6 := congrArg₂ (fun t z : ℝ => t-z) c (show 15*B*A-30*A^3=15*Y*X-30*X^3 by
      change A=X at a; change B=Y at b; rw [a,b])
    dsimp only [A,B,X,Y] at c4 c6
    rw [kn.1,kn.2.1,km.1,km.2.1] at c4
    rw [kn.1,kn.2.1,kn.2.2,km.1,km.2.1,km.2.2] at c6
    have four : d^4*((N:ℝ)^4-1)=e^4*((M:ℝ)^4-1) := by linear_combination -15*c4/2
    have six : d^6*((N:ℝ)^6-1)=e^6*((M:ℝ)^6-1) := by linear_combination 63*c6/16
    have shape : ((N:ℝ)^6-1)^2/((N:ℝ)^4-1)^3=((M:ℝ)^6-1)^2/((M:ℝ)^4-1)^3 := by
      calc _ = (d^6*((N:ℝ)^6-1))^2/(d^4*((N:ℝ)^4-1))^3 := by rw [mul_pow,mul_pow]; field_simp
           _ = (e^6*((M:ℝ)^6-1))^2/(e^4*((M:ℝ)^4-1))^3 := by rw [four,six]
           _ = _ := by rw [mul_pow,mul_pow]; field_simp
    have sz : (N:ℝ)^2=(M:ℝ)^2 := by
      apply gridShape.injOn (one_lt_pow₀ npos (by decide)) (one_lt_pow₀ mpos (by decide))
      convert shape using 1 <;> ring
    have Npos : 0≤(N:ℝ) := by positivity
    have Mpos : 0≤(M:ℝ) := by positivity
    have same : N=M := by exact_mod_cast (sq_eq_sq₀ Npos Mpos).mp sz
    subst M
    have ed := mul_right_cancel₀ (sub_ne_zero.mpr (one_lt_pow₀ npos (by decide : 4≠0)).ne') four
    have eq : d=e := (pow_left_inj₀ pd.le pe.le (by decide : 4≠0)).mp ed
    subst e; exact ⟨rfl,rfl,mn,by linarith only [a]⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; rfl

end MathlibExt.Probability
