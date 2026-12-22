/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace InformationTheory
open Set Real

/-- **Coincident Poisson singletons have a second safe exposure only up to a sharp rate ratio.**
Two counters have fixed marginal rates $1,m$, with $m>5/2$. A common shock of rate $c$ is
added to independent private streams of rates $1-c,m-c$. At exposure $t$ the probability
of exactly one count on each counter is $S(t,c)$ below. Call the exposure safe if increasing
the common rate has nonnegative local effect at every interior $c$. For exposures above one
the entire safe set is cut out by one quadratic inequality. It is nonempty exactly when
$m^2-3m+1\le0$; at equality it consists of a single exposure. Thus greater exposure need
not make a joint-singleton reading a reliable directional measure of shared shocks.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.17, p. 178, poses a problem about independent Poisson counts.
Proved here: the upper safe-exposure island for singleton pairs at fixed marginal intensities.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem coincident_singleton_safe_island (m : ℝ) (mh : 5 / 2 < m) :
    let S := fun t c : ℝ => exp (-(1+m-c)*t)*(t*c+t^2*(1-c)*(m-c))
    let safe := fun t : ℝ => ∀ c∈Ioo (0:ℝ) 1,0≤deriv (S t) c
    let G := fun t : ℝ => (m-1)^2*t^2-2*(m+1)*t+5
    let a := (m+1)/(m-1)^2
    (∀ t>1,safe t ↔ G t≤0) ∧ ((∃ t>1,safe t) ↔ m^2-3*m+1≤0) ∧
      (m^2-3*m+1=0 → ∀ t>1,safe t ↔ t=a) := by
  intro S safe G a; let D := fun t c : ℝ => 1+t*(3*c-1-m)+t^2*(1-c)*(m-c)
  have sign t (tp : 0<t) c : 0≤deriv (S t) c ↔ 0≤D t c := by
    have e : HasDerivAt (fun c : ℝ => -(1+m-c)*t) t c := by
      have e := (((hasDerivAt_id c).const_sub (1+m)).neg).mul_const t
      apply e.congr_deriv; ring
    have poly : HasDerivAt (fun c : ℝ => t*c+t^2*(1-c)*(m-c)) (t+t^2*(2*c-1-m)) c := by
      apply (((hasDerivAt_id c).const_mul t).add ((((hasDerivAt_id c).const_sub 1).const_mul
        (t^2)).mul ((hasDerivAt_id c).const_sub m))).congr_deriv; simp only [id]; ring
    have der : deriv (S t) c=t*exp (-(1+m-c)*t)*D t c := by
      apply ((e.exp.mul poly).congr_deriv ?_).deriv; dsimp only [D]; ring
    rw [der,mul_nonneg_iff_of_pos_left (mul_pos tp (exp_pos _))]
  have square t c : 4*D t c=(2*t*c-t*(m+1)+3)^2-G t := by dsimp only [D,G]; ring
  have form t (tt : 1<t) : safe t ↔ G t≤0 := by
    have tp := zero_lt_one.trans tt
    constructor
    · intro all; have pos c (ci : c∈Ioo (0:ℝ) 1) := (sign t tp c).mp (all c ci)
      have closed : IsClosed {c : ℝ | 0≤D t c} := by apply isClosed_le continuous_const; fun_prop
      have incl := closure_minimal (show Ioo (0:ℝ) 1 ⊆ {c : ℝ | 0≤D t c} from
        fun c ci => pos c ci) closed
      rw [closure_Ioo (by norm_num : (0:ℝ)≠1)] at incl
      have endpt : 0≤D t 1 := incl (right_mem_Icc.mpr (by norm_num)); dsimp only [D] at endpt
      let c := (t*(m+1)-3)/(2*t)
      have ml : 0<m-2 := by linarith only [mh]
      have e : t*(m-1)<3 := by
        apply (mul_lt_mul_iff_left₀ ml).mp
        nlinarith only [mul_nonneg (show 0≤m-1 by linarith only [mh]) endpt,mh]
      have high : c<1 := (div_lt_one (by positivity)).mpr (by linarith only [e])
      have mp : 0<m+1 := by linarith only [mh]
      have low : 0<c := div_pos (by nlinarith only [mul_pos (sub_pos.mpr tt) mp,mh])
        (by positivity)
      have id : 2*t*c-t*(m+1)+3=0 := by dsimp only [c]; field_simp; ring
      have q := square t c; rw [id] at q; linarith only [q,pos c ⟨low,high⟩]
    · intro g c _; apply (sign t tp c).mpr; linarith only [square t c,g,sq_nonneg (2*t*c-t*(m+1)+3)]
  have mp : 0<m-1 := by linarith only [mh]
  have dp := sq_pos_of_pos mp
  have aeq : a*(m-1)^2=m+1 := div_mul_cancel₀ _ dp.ne'
  have q t : (m-1)^2*G t=((m-1)^2*t-(m+1))^2+4*(m^2-3*m+1) := by dsimp only [G]; ring
  have amin : (m-1)^2*G a=4*(m^2-3*m+1) := by
    rw [q,mul_comm ((m-1)^2) a,aeq,sub_self,zero_pow (by decide),zero_add]
  refine ⟨form,?_,?_⟩
  · constructor
    · rintro ⟨t,tt,good⟩; have v := mul_nonpos_of_nonneg_of_nonpos dp.le ((form t tt).mp good)
      nlinarith only [v,q t,sq_nonneg ((m-1)^2*t-(m+1))]
    · intro g; have small : m<3 := by
        by_contra! no
        nlinarith only [mul_nonneg (show 0≤m by linarith only [mh]) (sub_nonneg.mpr no),g]
      have mpos : 0<m := by linarith only [mh]
      have more : 1<a := (one_lt_div dp).mpr (by nlinarith only [mul_pos mpos (sub_pos.mpr small)])
      refine ⟨a,more,(form a more).mpr ?_⟩
      apply nonpos_of_mul_nonpos_right _ dp; linarith only [amin,g]
  · intro zero t tt; rw [form t tt]; constructor
    · intro gt; have e := q t; rw [zero,mul_zero,add_zero] at e
      have z : ((m-1)^2*t-(m+1))^2=0 := le_antisymm
        (e ▸ mul_nonpos_of_nonneg_of_nonpos dp.le gt) (sq_nonneg _)
      apply mul_right_cancel₀ dp.ne'; nlinarith only [sq_eq_zero_iff.mp z,aeq]
    · rintro rfl; rw [zero,mul_zero] at amin
      exact le_of_eq ((mul_eq_zero.mp amin).resolve_left dp.ne')

end InformationTheory
