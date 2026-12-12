/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Set MeasureTheory ProbabilityTheory Real

/-- **Two ordered interior quantiles fix a Gaussian location and positive scale.**
At probabilities $p<q$ write $z_p,z_q$ for the corresponding standard-normal quantiles.
Given target values $x<y$, the unique scale is $(y-x)/(z_q-z_p)$ and the unique location
is $x-sz_p$. At any third interior level $u$, the fitted quantile is
$x+(y-x)(z_u-z_p)/(z_q-z_p)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, specifies the standard Gaussian density and cdf.
The two-quantile calibration problem, its explicit unique positive-scale solution and the
resulting consistency test at a third interior probability are proved here. -/
theorem gaussian_two_quantile_calibration (p q : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) (pq : p < q) (x y : ℝ) (xy : x < y) :
    let z := cdfQuantile (gaussianReal 0 1)
    let s := (y-x)/(z q-z p)
    let a := x-s*z p
    let Q := fun m (v : NNReal) => cdfQuantile (gaussianReal m v)
    0<s ∧ (∃! mv : ℝ × NNReal, mv.2≠0 ∧ Q mv.1 mv.2 p=x ∧ Q mv.1 mv.2 q=y) ∧
      ∀ m v,v≠0 → Q m v p=x → Q m v q=y → m=a ∧ sqrt (v:ℝ)=s ∧
        ∀ u ∈ Ioo (0:ℝ) 1,Q m v u=x+(y-x)*(z u-z p)/(z q-z p) := by
  intro z s a Q
  let Φ := cdf (gaussianReal 0 1)
  have hit u (h : u∈Ioo (0:ℝ) 1) : Φ (z u)=u := cdf_cdfQuantile_eq_of_continuous _
    (continuous_cdf_gaussianReal 0 one_ne_zero) h
  have mono := strictMono_cdf_gaussianReal 0 one_ne_zero
  have gap : 0<z q-z p := sub_pos.mpr (mono.lt_iff_lt.mp (by
    change Φ (z p)<Φ (z q); rw [hit p hp,hit q hq]; exact pq))
  have sp : 0<s := div_pos (sub_pos.mpr xy) gap
  have form m (v : NNReal) (nv : v≠0) u (hu : u∈Ioo (0:ℝ) 1) : Q m v u=m+sqrt (v:ℝ)*z u := by
    have vp : 0<(v:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr nv)
    have c := cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_gaussianReal m nv) hu
    change cdf (gaussianReal m v) (Q m v u)=u at c; rw [cdf_gaussianReal_eq_std m _ nv] at c
    have eq := mono.injective (c.trans (hit u hu).symm)
    have e := (div_eq_iff (sqrt_pos.mpr vp).ne').mp eq; linarith only [e]
  have pars m v (nv : v≠0) (hx : Q m v p=x) (hy : Q m v q=y) : m=a ∧ sqrt (v:ℝ)=s := by
    rw [form m v nv p hp] at hx; rw [form m v nv q hq] at hy
    have eq : sqrt (v:ℝ)=s := (eq_div_iff gap.ne').mpr (by linarith only [hx,hy])
    exact ⟨by dsimp [a]; rw [←eq]; linarith,eq⟩
  let v : NNReal := ⟨s^2,sq_nonneg _⟩
  have vp : 0<v := by exact_mod_cast (sq_pos_of_pos sp)
  have sv : sqrt (v:ℝ)=s := sqrt_sq sp.le
  refine ⟨sp,⟨(a,v),⟨vp.ne',?_,?_⟩,?_⟩,?_⟩
  · rw [form a v vp.ne' p hp,sv]; dsimp [a]; ring
  · rw [form a v vp.ne' q hq,sv]; dsimp [a,s]; field_simp; ring
  · rintro ⟨m,w⟩ ⟨nw,hx,hy⟩; obtain ⟨loc,scale⟩ := pars m w nw hx hy; apply Prod.ext loc
    apply Subtype.ext; exact (sq_sqrt w.coe_nonneg).symm.trans (congrArg (fun t : ℝ => t^2) scale)
  · intro m w nw hx hy; obtain ⟨loc,scale⟩ := pars m w nw hx hy; refine ⟨loc,scale,?_⟩
    intro u hu; rw [form m w nw u hu,loc,scale]; dsimp [a,s]; ring

end MathlibExt.Probability
