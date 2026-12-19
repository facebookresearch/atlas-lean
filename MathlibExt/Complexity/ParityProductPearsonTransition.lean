/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Pure triple parity causes a nonzero-bias tie at the Pearson product-fit transition.**
The target density on three fair signs is $1+hxyz$, where $0<h<1$. All pairs are
independent under this law. Fit arbitrary independent signs by minimizing reverse
Pearson divergence. After an additive constant and positive rescaling the loss is
$L$ below. The fair product is optimal precisely up to an explicit threshold. At the
threshold a product with three strictly positive biases also minimizes the loss, and
above it that same product already beats the fair one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(c), p. 38, defines chi-square distance. The product-fit
transition and its coexistence point are proved here. -/
theorem parity_product_pearson_transition (h : ℝ) (coupling : h ∈ Ioo (0 : ℝ) 1) :
    let t := (sqrt 5-1)/2; let u := sqrt t; let H := (1+t)^2/(4*u)
    let L := fun h a b c : ℝ => (1+a^2)*(1+b^2)*(1+c^2)-8*h*a*b*c
    0<H ∧ H<1 ∧ 0<u ∧ u<1 ∧
      ((∀ a∈Icc (-1:ℝ) 1,∀ b∈Icc (-1:ℝ) 1,∀ c∈Icc (-1:ℝ) 1,1≤L h a b c) ↔ h≤H) ∧
      L H u u u=1 ∧ (H<h → L h u u u<1) := by
  intro t u H L; have ph := coupling.1; have five := sq_sqrt (by norm_num : (0:ℝ)≤5)
  have gt : 0<t := by dsimp only [t]; nlinarith only [five,sqrt_nonneg 5,sq_nonneg (sqrt 5-1)]
  have cap : t<1 := by dsimp only [t]; nlinarith only [five,sq_nonneg (sqrt 5-3)]
  have eq : t^2+t=1 := by dsimp only [t]; linear_combination five/4
  have pu : 0<u := sqrt_pos.mpr gt; have uu : u^2=t := sq_sqrt gt.le
  have cu : u<1 := by nlinarith only [uu,cap,pu,sq_nonneg (u-1)]
  have id : H*(4*u)=(1+t)^2 := div_mul_cancel₀ _ (by positivity)
  have hp : 0<H := div_pos (sq_pos_of_pos (by positivity)) (by positivity)
  have quart : (1+t)^4=5+3*t := by linear_combination (t^2+3*t+4)*eq
  have sqH : 16*H^2*t=5+3*t := by
    rw [←quart,show (1+t)^4=((1+t)^2)^2 by ring,←id,←uu]; ring
  have hcap : H<1 := by
    have half : 1/2<t := by by_contra! h; nlinarith only [eq,mul_nonneg gt.le (sub_nonneg.mpr h),h]
    dsimp only [H]; apply (div_lt_one (by positivity)).mpr
    apply (sq_lt_sq₀ (sq_nonneg _) (by positivity)).mp
    nlinarith only [quart,uu,half]
  have threshold : 16*H^2=8+5*t := by
    apply mul_right_cancel₀ gt.ne'; linear_combination sqH-5*eq
  have bound v (pv : 0≤v) : 16*H^2*v≤(2+v)*(1+v)^2 := by
    have stat : t^3+2*t^2=1 := by linear_combination (t+1)*eq
    have factor : (2+v)*(1+v)^2-16*H^2*v=(v-t)^2*(v+4+2*t) := by
      linear_combination -2*stat+3*v*eq-v*threshold
    nlinarith only [factor,mul_nonneg (sq_nonneg (v-t)) (show 0≤v+4+2*t by linarith only [pv,gt])]
  have tie : L H u u u=1 := by
    dsimp only [L]; rw [uu,show 8*H*u*u*u=2*t*(1+t)^2 by
      linear_combination 2*u^2*id+2*(1+t)^2*uu]; linear_combination -t*eq
  have improves (large : H<h) : L h u u u<1 := by
    dsimp only [L] at tie ⊢; nlinarith only [tie,mul_pos (sub_pos.mpr large) (pow_pos pu 3)]
  refine ⟨hp,hcap,pu,cu,⟨?_,?_⟩,tie,improves⟩
  · intro good; by_contra! no; have hu : u∈Icc (-1:ℝ) 1 := ⟨by linarith only [pu],cu.le⟩
    exact (improves no).not_ge (good _ hu _ hu _ hu)
  · intro small a _ b _ c _; let v := |b*c|; let D := (1+b^2)*(1+c^2)
    have pv : 0≤v := abs_nonneg _; have vv : v^2=(b*c)^2 := sq_abs _
    have ds : (1+v)^2≤D := by
      dsimp only [D]; have av : v = |b| * |c| := abs_mul b c
      nlinarith only [sq_nonneg (|b| - |c|),sq_abs b,sq_abs c,vv,av]
    have pd : 0<D := by dsimp only [D]; positivity
    have g : 16*h^2*v^2≤D*(D-1) := by
      have q := mul_le_mul_of_nonneg_right (bound v pv) pv
      have grow := mul_nonneg (sub_nonneg.mpr ds)
        (show 0≤D+(1+v)^2-1 by nlinarith only [pv,ds,sq_nonneg v])
      have h2 := sub_nonneg.mpr (pow_le_pow_left₀ ph.le small 2)
      nlinarith only [q,grow,mul_nonneg h2 (sq_nonneg v)]
    by_contra! bad; have test := mul_neg_of_pos_of_neg pd (sub_neg.mpr bad)
    dsimp only [L] at test; rw [mul_assoc (1+a^2) (1+b^2) (1+c^2)] at test
    change D*((1+a^2)*D-8*h*a*b*c-1)<0 at test
    nlinarith only [test,g,vv,sq_nonneg (D*a-4*h*b*c),congrArg (fun z : ℝ => h^2*z) vv]

end MathlibExt.Probability
