/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **Copying both importance draws can minimize squared error while maximizing absolute bias.**
Estimate a binary target mass $0<p<1/2$ with the self-normalized weighted average of two
proposal draws. Both draws have marginal success chance $0<q<p$ but their dependence is free.
Write $a$ for their joint success probability; its full range is $[0,q]$. Absolute bias is
strictly increasing in $a$. Squared error, however, is minimized by exact copies ($a=q$) for all
sufficiently small $q$, and by never drawing two successes ($a=0$) above a sharp switch. Let
$m=p+\sqrt{p^2-p+1/2}$ and $h=p(1-m)/(p(1-m)+(1-p)m)$. Then $0<h<p$ and at $q=h$ every coupling
has the same squared error. Outside this tie the stated optimizer is unique in joint success
probability.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.28, p. 337, studies ordinary importance sampling
with independent draws.
Proved here: the exact bias-versus-risk reversal for two coupled importance draws.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem importance_pair_copy_switch (p : ℝ) (pi : p ∈ Ioo (0 : ℝ) (1 / 2)) :
    let m:=p+Real.sqrt (p^2-p+1/2); let h:=p*(1-m)/(p*(1-m)+(1-p)*m)
    h∈Ioo 0 p ∧ ∀ q∈Ioo 0 p,let u:=p*(1-q)/(p*(1-q)+(1-p)*q)
      let E:=fun a : ℝ => a+2*(q-a)*u
      let R:=fun a : ℝ => a*(1-p)^2+(1-2*q+a)*p^2+2*(q-a)*(u-p)^2
      StrictMonoOn (fun a => |E a-p|) (Icc 0 q) ∧ ∀ a∈Icc 0 q,
        (∀ b∈Icc 0 q,R a≤R b) ↔ (q<h → a=q) ∧ (h<q → a=0) := by
  intro m h; obtain ⟨pp,ph⟩:=pi; let z:=Real.sqrt (p^2-p+1/2)
  have zp : 0<z := Real.sqrt_pos.mpr (by nlinarith only [sq_nonneg (p-1/2)])
  have sq : z^2=p^2-p+1/2 := Real.sq_sqrt (by nlinarith only [sq_nonneg (p-1/2)])
  have mp : 1/2<m := by
    change 1/2<p+z; by_contra! le
    nlinarith only [sq,mul_self_le_mul_self zp.le (show z≤1/2-p by linarith)]
  have mu : m<1 := by
    change p+z<1; by_contra! le
    nlinarith only [sq,mul_self_le_mul_self (show 0≤1-p by linarith) (by linarith : 1-p≤z),ph]
  let D:=p*(1-m)+(1-p)*m
  have dp : 0<D := add_pos (mul_pos pp (sub_pos.mpr mu)) (mul_pos (by linarith) (by linarith))
  have hp : 0<h := div_pos (mul_pos pp (sub_pos.mpr mu)) dp
  have hu : h<p := by
    apply (div_lt_iff₀ dp).mpr; dsimp only [D]
    nlinarith only [mul_pos (mul_pos pp (show 0<1-p by linarith)) (show 0<2*m-1 by linarith)]
  refine ⟨⟨hp,hu⟩,?_⟩; intro q qi u E R
  have den := add_pos (mul_pos pp (show 0<1-q by linarith [qi.2]))
    (mul_pos (show 0<1-p by linarith) qi.1)
  have e : u*(p*(1-q)+(1-p)*q)=p*(1-q) := div_mul_cancel₀ _ den.ne'
  have half : 1/2<u := by apply (lt_div_iff₀ den).mpr; linarith only [qi.2]
  have side : ∀ a≥0,E a<p := by
    intro a ap; dsimp only [E]; apply lt_of_mul_lt_mul_right _ den.le
    nlinarith only [congrArg (fun x=>2*(q-a)*x) e,
      mul_pos (mul_pos pp (sub_pos.mpr qi.2)) (show 0<1-2*q by linarith [qi.2]),
      mul_nonneg ap (sub_nonneg.mpr qi.2.le)]
  have balance : h*D=p*(1-m) := div_mul_cancel₀ _ dp.ne'
  have law : (u-m)*(p*(1-q)+(1-p)*q)=(h-q)*D := by
    dsimp only [D] at balance ⊢; linear_combination e-balance
  let k:=(1-p)^2+p^2-2*(u-p)^2
  have fac : k=2*(m-u)*(z+(u-p)) := by dsimp only [k]; change _=2*(p+z-u)*_; nlinarith only [sq]
  have kp : 0<z+(u-p) := by linarith
  have gain a b : R a-R b=(a-b)*k := by dsimp only [R,k]; ring
  have rev (l : q<h) : k<0 := by
    have pos:=pos_of_mul_pos_left (law.trans_gt (mul_pos (sub_pos.mpr l) dp)) den.le
    rw [fac]; exact mul_neg_of_neg_of_pos (by linarith) kp
  have forward (l : h<q) : 0<k := by
    have neg:=neg_of_mul_neg_left (law.trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr l) dp)) den.le
    rw [fac]; exact mul_pos (by linarith) kp
  constructor
  · intro a ha b hb lt
    change abs (E a-p) < abs (E b-p)
    rw [abs_of_neg (sub_neg.mpr (side _ ha.1)),abs_of_neg (sub_neg.mpr (side _ hb.1))]
    dsimp only [E]; nlinarith only [mul_pos (sub_pos.mpr lt) (show 0<2*u-1 by linarith)]
  · intro a ai; constructor
    · intro best; constructor
      · intro l; by_contra ne; have := best q ⟨qi.1.le,le_rfl⟩
        nlinarith only [this,gain a q,
          mul_pos_of_neg_of_neg (sub_neg.mpr (lt_of_le_of_ne ai.2 ne)) (rev l)]
      · intro l; by_contra ne; have := best 0 ⟨le_rfl,qi.1.le⟩
        nlinarith only [this,gain a 0,mul_pos (lt_of_le_of_ne ai.1 (Ne.symm ne)) (forward l)]
    · rintro ⟨lo,hi⟩ b bi; rcases lt_trichotomy q h with l|eq|r
      · rw [lo l]
        nlinarith only [gain q b,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr bi.2) (rev l).le]
      · have um : u=m := by
          have z0 : (h-q)*D=0 := by rw [eq,sub_self,zero_mul]
          exact sub_eq_zero.mp ((mul_eq_zero.mp (law.trans z0)).resolve_right den.ne')
        rw [um,sub_self,mul_zero,zero_mul] at fac
        have gg:=gain a b; rw [fac,mul_zero] at gg; linarith only [gg]
      · rw [hi r]; nlinarith only [gain 0 b,
          mul_nonpos_of_nonpos_of_nonneg (by linarith only [bi.1] : 0-b≤0) (forward r).le]

end InformationTheory
