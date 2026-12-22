/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **Poisson singleton bits overtake empty-gate bits at a unique mean between two and three.**
For a Poisson count with unknown positive mean $t$, compare two equally costly one-bit
readouts: one signals an empty gate, the other signals exactly one count. Their local Fisher
informations for $t$ agree at precisely one positive mean $c$, characterized by
$e^c(c^2-3c+1)+2c-1=0$. The empty-gate bit carries more information below $c$, the singleton
bit above it, and $2<c<3$. This compares the two statistics at the same exposure; it does not
optimize acquisition time.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.12, p. 177, displays the Poisson count law, and Exercise I.46,
p. 184, asks about information under processing. Proved here: the empty-versus-singleton switch.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem poisson_empty_singleton_bit_switch :
    let p := fun t : ℝ => exp (-t); let q := fun t : ℝ => t*exp (-t)
    let I := fun (f : ℝ → ℝ) (t : ℝ) => (deriv f t)^2/(f t*(1-f t))
    let F := fun t : ℝ => exp t*(t^2-3*t+1)+2*t-1
    ∃ c∈Ioo (2:ℝ) 3,F c=0 ∧ ∀ t>0,
      (I p t=I q t ↔ t=c) ∧ (I p t<I q t ↔ c<t) ∧ (I q t<I p t ↔ t<c) := by
  intro p q I F
  have den t (tp : 0<t) : 0<exp t-1 ∧ 0<exp t-t := by
    refine ⟨sub_pos.mpr (one_lt_exp_iff.mpr tp),?_⟩; linarith only [add_one_lt_exp tp.ne']
  have first t (tp : 0<t) : I p t=1/(exp t-1) := by
    have d : HasDerivAt p (-exp (-t)) t := by
      convert ((hasDerivAt_id t).neg.exp) using 1 <;> simp [p]
    dsimp only [I]; rw [d.deriv]; dsimp only [p]; rw [exp_neg]; have z := (den t tp).1
    field_simp
  have second t (tp : 0<t) : I q t=(1-t)^2/(t*(exp t-t)) := by
    have d : HasDerivAt q ((1-t)*exp (-t)) t := by
      convert ((hasDerivAt_id t).mul ((hasDerivAt_id t).neg.exp))
        using 1 <;> first | rfl | simp; ring
    dsimp only [I]; rw [d.deriv]; dsimp only [q]; rw [exp_neg]; have z := (den t tp).2
    field_simp
  have gap t (tp : 0<t) : (I q t-I p t)*((exp t-1)*(t*(exp t-t)))=F t := by
    rw [first _ tp,second _ tp]; dsimp only [F]; obtain ⟨ep,et⟩ := den t tp; field_simp; ring
  have low t (tp : 0<t) (bound : t≤2) : F t<0 := by
    have ep := exp_pos t; have tan := add_one_lt_exp tp.ne'
    rcases le_total t 1 with lo|hi
    · have h : exp t-1<t*exp t := by
        have v := mul_lt_mul_of_pos_right (add_one_lt_exp (neg_ne_zero.mpr tp.ne')) ep
        rw [exp_neg,inv_mul_cancel₀ ep.ne'] at v; linarith only [v]
      have z : (1-t)^2≤1-t := by nlinarith only [mul_nonneg tp.le (sub_nonneg.mpr lo)]
      have z' : (1-t)^2*exp t<exp t-t := by
        nlinarith only [mul_le_mul_of_nonneg_right z ep.le,mul_pos tp (den _ tp).1]
      have h' := mul_le_mul_of_nonneg_left h.le (sq_nonneg (1-t))
      dsimp only [F]; nlinarith only [h',mul_lt_mul_of_pos_right z' tp]
    · have h : (1-t)^2≤1 := by nlinarith only [mul_nonneg tp.le (sub_nonneg.mpr bound)]
      rcases hi.lt_or_eq with strict|eq
      · have v := mul_pos (sub_pos.mpr strict) (sub_pos.mpr tan)
        dsimp only [F]; nlinarith only [v,mul_le_mul_of_nonneg_right h (den _ tp).1.le]
      · rw [←eq]; dsimp only [F]; norm_num; linarith only [add_one_lt_exp (by norm_num : (1:ℝ)≠0)]
  have der t : HasDerivAt F (exp t*((t-2)*(t+1))+2) t := by
    have a := (hasDerivAt_id t).pow 2; have b := (hasDerivAt_id t).const_mul 3
    convert (((((hasDerivAt_exp t).mul ((a.sub b).add_const 1)).add
      ((hasDerivAt_id t).const_mul 2)).sub_const 1)) using 1 <;> first | rfl | simp; ring
  have inc : StrictMonoOn F (Ici 2) := strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun t _ => (der t).continuousAt.continuousWithinAt) (by
      rw [interior_Ici]; intro t ht; rw [(der t).deriv]; have t2 : 2<t := ht
      have e := mul_pos (exp_pos t) (mul_pos (sub_pos.mpr t2) (by linarith only [t2] : 0<t+1))
      linarith only [e])
  have left := low 2 (by norm_num) le_rfl
  have right : 0<F 3 := by dsimp only [F]; nlinarith only [exp_pos (3:ℝ)]
  have cont : Continuous F := by dsimp only [F]; fun_prop
  obtain ⟨c,mem,zero⟩ := intermediate_value_Icc (by norm_num : (2:ℝ)≤3)
    cont.continuousOn ⟨left.le,right.le⟩
  have cl : 2<c := lt_of_le_of_ne mem.1 (fun e => left.ne (e ▸ zero))
  have cr : c<3 := lt_of_le_of_ne mem.2 (fun e => right.ne' (e ▸ zero))
  refine ⟨c,⟨cl,cr⟩,zero,?_⟩; intro t tp
  have e := gap t tp; have pos := mul_pos (den _ tp).1 (mul_pos tp (den _ tp).2)
  rcases lt_trichotomy t c with l|rfl|r
  · have h : F t<0 := by
      rcases le_total t 2 with a|a
      · exact low _ tp a
      · exact zero ▸ inc a cl.le l
    have g := neg_of_mul_neg_left (e ▸ h) pos.le
    exact ⟨iff_of_false (sub_neg.mp g).ne.symm l.ne,iff_of_false (sub_neg.mp g).not_gt l.not_gt,
      iff_of_true (sub_neg.mp g) l⟩
  · rw [zero] at e; have h := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right pos.ne')
    rw [h]; simp
  · have h : 0<F t := zero ▸ inc cl.le (cl.trans r).le r
    have g := sub_pos.mp (pos_of_mul_pos_left (e ▸ h) pos.le)
    exact ⟨iff_of_false g.ne r.ne.symm,iff_of_true g r,iff_of_false g.not_gt r.not_gt⟩

end InformationTheory
