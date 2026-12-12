/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **A three-category Laplace reading has a unique maximin location-and-scale cutoff.**
Two cuts at $-t,t$ give a single ternary reading at unit scale and zero center. A local path
moves the center by $vu$ and multiplies the scale by $e^{wu}$. The location and log-scale
information coefficients are $e^{-t}$ and $t^2/(e^t-1)$, with no cross term. The smaller
coefficient is uniquely maximized where they agree: $t^2=1-e^{-t}$, with $1/2<t<1$.
At that cut every unit direction has the same information; away from it at least one of the
two coordinate directions is strictly worse.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.46, p. 184 (Fisher information under processing).
Proved here: directional information and the maximin common cutoff for ternary Laplace data.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem three_bin_laplace_information_balance :
    let A := fun t : ℝ => exp (-t); let B := fun t : ℝ => t^2/(exp t-1)
    let tail := fun t v w u : ℝ => exp ((-t+v*u)*exp (-w*u))/2
    let I := fun t v w : ℝ => let p := tail t v w 0; let l := deriv (tail t (-v) w) 0
      let r := deriv (tail t v w) 0; l^2/p+r^2/p+(l+r)^2/(1-2*p)
    (∀ t>0,∀ v w : ℝ,I t v w=A t*v^2+B t*w^2) ∧
      ∃ c∈Ioo (1/2:ℝ) 1,c^2=1-exp (-c) ∧ A c=B c ∧
        (∀ v w : ℝ,v^2+w^2=1 → I c v w=A c) ∧
        ∀ t>0,t≠c → min (I t 1 0) (I t 0 1)<A c := by
  intro A B tail I
  have diff t v w : deriv (tail t v w) 0=exp (-t)*(v+t*w)/2 := by
    have a := ((hasDerivAt_id (0:ℝ)).const_mul v).const_add (-t)
    have b := ((hasDerivAt_id (0:ℝ)).const_mul (-w)).exp
    convert ((a.mul b).exp.div_const 2).deriv using 1 <;> first | rfl | simp
  have form t (tp : 0<t) v w : I t v w=A t*v^2+B t*w^2 := by
    dsimp only [I]; rw [diff,diff]; dsimp only [tail,A,B]
    simp only [mul_zero,exp_zero,add_zero,mul_one]
    rw [exp_neg]; have e := one_lt_exp_iff.mpr tp
    have z : 1-2*((exp t)⁻¹/2)=(exp t-1)/exp t := by field_simp
    rw [z]; field_simp [(sub_pos.mpr e).ne']; ring
  let F := fun x : ℝ => x^2+exp (-x)-1
  have lo : F (1/2)<0 := by
    have bound := add_one_lt_exp (by norm_num : (1/2:ℝ)≠0)
    dsimp only [F]; rw [exp_neg]
    have q : (exp (1/2:ℝ))⁻¹<2/3 := (inv_lt_comm₀ (exp_pos _) (by norm_num)).mpr (by
      norm_num; linarith only [bound])
    linarith only [q]
  have hi : 0<F 1 := by dsimp only [F]; linarith only [exp_pos (-(1:ℝ))]
  have image := intermediate_value_Icc (show (1/2:ℝ)≤1 by norm_num) (f:=F)
    (by dsimp only [F]; fun_prop)
  obtain ⟨c,cc,zero⟩ := image (show (0:ℝ)∈Icc (F (1/2)) (F 1) from ⟨lo.le,hi.le⟩)
  have cl : 1/2<c := lt_of_le_of_ne cc.1 (by rintro rfl; linarith only [lo,zero])
  have cu : c<1 := lt_of_le_of_ne cc.2 (by rintro rfl; linarith only [hi,zero])
  have cp : 0<c := by linarith only [cl]
  have root : c^2=1-exp (-c) := by dsimp only [F] at zero; linarith only [zero]
  have eq : A c=B c := by
    dsimp only [A,B]; rw [root,exp_neg]; field_simp [(sub_pos.mpr (one_lt_exp_iff.mpr cp)).ne']
  have db x (xp : 0<x) : HasDerivAt B (x*((2-x)*exp x-2)/(exp x-1)^2) x := by
    convert ((hasDerivAt_id x).pow 2).div ((hasDerivAt_exp x).sub_const 1)
      (sub_pos.mpr (one_lt_exp_iff.mpr xp)).ne' using 1 <;> first | rfl | simp; ring
  have inc : StrictMonoOn B (Ioc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
      (fun x h => (db x h.1).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Ioc] at hx; rw [(db x hx.1).deriv]
    apply div_pos (mul_pos hx.1 _) (sq_pos_of_pos (sub_pos.mpr (one_lt_exp_iff.mpr hx.1)))
    nlinarith only [mul_lt_mul_of_pos_left (add_one_lt_exp hx.1.ne')
      (by linarith only [hx.2] : 0<2-x),mul_pos hx.1 (sub_pos.mpr hx.2)]
  refine ⟨form,c,⟨cl,cu⟩,root,eq,?_,?_⟩
  · intro v w unit; rw [form _ cp,←eq,←mul_add,unit,mul_one]
  · intro t tp ne; rw [form _ tp,form _ tp]; norm_num
    rcases lt_or_gt_of_ne ne with l|r
    · rw [eq]; exact Or.inr (inc ⟨tp,(l.trans cu).le⟩ ⟨cp,cu.le⟩ l)
    · exact Or.inl (exp_lt_exp.mpr (neg_lt_neg r))

end InformationTheory
