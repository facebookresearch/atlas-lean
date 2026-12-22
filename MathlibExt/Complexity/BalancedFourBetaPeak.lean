/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Balanced four-bit beta panels have a sharp concentration transition.**
A beta prior has mean $p\in(0,1)$ and concentration $t>0$. Let $P(t)$ be the probability
of exactly two successes in four conditionally independent trials. If $p(1-p)\ge1/6$,
$P$ is strictly increasing. Otherwise it increases up to one finite concentration and
then decreases strictly. The change occurs beyond concentration one, at the unique
positive root of the displayed quartic.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, asks about a product-bit law conditional on a
uniformly chosen common bias. The concentration transition for a four-trial beta mixture is
proved here. -/
theorem balanced_four_beta_peak (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    let v := p*(1-p)
    let P := fun t : ℝ => 6*(p*t)*(p*t+1)*((1-p)*t)*((1-p)*t+1)/(t*(t+1)*(t+2)*(t+3))
    let D := fun t : ℝ => (6*v-1)*t^4+(22*v-2)*t^3+(18*v+5)*t^2+12*t+6
    (1/6≤v → StrictMonoOn P (Ioi 0)) ∧ (v<1/6 → ∃ z>1,D z=0 ∧
      (∀ t>0,D t=0 ↔ t=z) ∧ StrictMonoOn P (Ioc 0 z) ∧ StrictAntiOn P (Ici z)) := by
  intro v P D; have pv : 0<v := mul_pos hp.1 (sub_pos.mpr hp.2)
  let f := fun t : ℝ => v*t^3+t^2+t
  let g := fun t : ℝ => (t+1)*(t+2)*(t+3)
  have pos t (pt : 0<t) : 0<g t := by dsimp only [g]; positivity
  have form t (pt : 0<t) : P t=6*v*(f t/g t) := by
    dsimp only [P,f,g,v]; field_simp; ring
  have der t (pt : 0<t) : HasDerivAt P (6*v*D t/(g t)^2) t := by
    have df : HasDerivAt f (3*v*t^2+2*t+1) t := by
      have u := (((hasDerivAt_id t).pow 3).const_mul v).add ((hasDerivAt_id t).pow 2)
      convert u.add (hasDerivAt_id t) using 1
      · funext x; rfl
      · dsimp; ring
    have dg : HasDerivAt g (3*t^2+12*t+11) t := by
      have u := ((hasDerivAt_id t).add_const 1).mul ((hasDerivAt_id t).add_const 2)
      convert u.mul ((hasDerivAt_id t).add_const 3) using 1
      · funext x; rfl
      · dsimp; ring
    have funEq : P =ᶠ[nhds t] (fun x => 6*v*(f x/g x)) :=
      (lt_mem_nhds pt).mono (fun x px => form x px)
    apply (Filter.EventuallyEq.hasDerivAt_iff funEq).mpr
    convert ((df.div dg (pos t pt).ne').const_mul (6*v)) using 1
    dsimp only [D,f,g]; ring
  have sign t (pt : 0<t) : (0<D t → 0<deriv P t) ∧ (D t<0 → deriv P t<0) := by
    rw [(der t pt).deriv]
    exact ⟨fun h => div_pos (mul_pos (mul_pos (by norm_num) pv) h)
      (sq_pos_of_pos (pos t pt)),
      fun h => div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by norm_num) pv) h)
      (sq_pos_of_pos (pos t pt))⟩
  constructor
  · intro big; apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · exact fun _ ht => (der _ ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ioi] at ht; apply (sign t ht).1
      have a : 0≤6*v-1 := by linarith only [big]
      have b : 0<22*v-2 := by linarith only [big]
      dsimp only [D]; have pt : 0<t := ht; positivity
  · intro small; let H := fun t : ℝ => (6*v-1)*t+(22*v-2)+(18*v+5)/t+12/t^2+6/t^3
    have relate t (pt : 0<t) : D t=t^3*H t := by dsimp only [D,H]; field_simp
    have mono : StrictAntiOn H (Ioi 0) := by
      intro t ht u hu lt; change 0<t at ht; change 0<u at hu
      have a := mul_lt_mul_of_neg_left lt (show 6*v-1<0 by linarith only [small])
      have b := div_lt_div_of_pos_left (show 0<18*v+5 by linarith only [pv]) ht lt
      have c := div_lt_div_of_pos_left (by norm_num : (0:ℝ)<12) (pow_pos ht 2)
        (pow_lt_pow_left₀ lt ht.le (by decide : 2≠0))
      have d := div_lt_div_of_pos_left (by norm_num : (0:ℝ)<6) (pow_pos ht 3)
        (pow_lt_pow_left₀ lt ht.le (by decide : 3≠0))
      dsimp only [H]; linarith only [a,b,c,d]
    let R := 1+(40*v+24)/(1-6*v)
    have den : 0<1-6*v := by linarith only [small]
    have R1 : 1<R := by
      dsimp only [R]; linarith only [div_pos (show 0<40*v+24 by linarith only [pv]) den]
    have pR := zero_lt_one.trans R1
    have lo : 0<H 1 := by dsimp only [H]; norm_num; linarith only [pv]
    have hi : H R<0 := by
      have a : (6*v-1)*R=(6*v-1)-(40*v+24) := by dsimp only [R]; field_simp [den.ne']; ring
      have b := div_le_self (show 0≤18*v+5 by linarith only [pv]) R1.le
      have c := div_le_self (by norm_num : (0:ℝ)≤12) (one_le_pow₀ R1.le (n := 2))
      have d := div_le_self (by norm_num : (0:ℝ)≤6) (one_le_pow₀ R1.le (n := 3))
      dsimp only [H]; rw [a]; linarith only [b,c,d,small]
    have cont : ContinuousOn H (Icc 1 R) := by
      dsimp only [H]; fun_prop (disch :=
        intro x hx; have e : 0<x := zero_lt_one.trans_le hx.1; positivity)
    obtain ⟨z,hz,zero⟩ := intermediate_value_Icc' R1.le cont ⟨hi.le,lo.le⟩
    have z1 := lt_of_le_of_ne hz.1 (by rintro rfl; exact lo.ne' zero)
    have pz := zero_lt_one.trans z1
    refine ⟨z,z1,by rw [relate _ pz,zero,mul_zero],?_,?_,?_⟩
    · intro t pt; rw [relate _ pt,mul_eq_zero,or_iff_right (pow_ne_zero 3 pt.ne')]
      exact ⟨fun v => mono.injOn pt pz (v.trans zero.symm),fun e => e ▸ zero⟩
    · apply strictMonoOn_of_deriv_pos (convex_Ioc 0 z)
      · exact fun _ ht => (der _ ht.1).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Ioc] at ht; apply (sign _ ht.1).1; rw [relate _ ht.1]
        exact mul_pos (pow_pos ht.1 _) (zero ▸ mono ht.1 pz ht.2)
    · apply strictAntiOn_of_deriv_neg (convex_Ici z)
      · exact fun _ ht => (der _ (pz.trans_le ht)).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Ici] at ht; have pt := pz.trans ht
        apply (sign _ pt).2; rw [relate _ pt]
        exact mul_neg_of_pos_of_neg (pow_pos pt _) ((mono pz pt ht).trans_eq zero)

end MathlibExt.Probability
