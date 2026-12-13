/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **A middle-class prevalence audit can leave exactly one rival response calibration.**
Three classes have positive first-wave shares in the ratio $A:1:B$. A nonrespondent gets
one independent second opportunity at the same class-specific response rate. With each
wave normalized separately, the class miss probabilities are $at,bt,ct$ for known
$0<a<b<c$ and unknown $0<t<1/c$. Reweight the first-wave shares by the inverse response
rates to get the population shares. Suppose the middle population share is then reported.
In the coordinate $u=(1-at)/(1-ct)$ a different calibration has the same middle share
precisely when its coordinate is $K/u$, where $K=A(b-a)/(B(c-b))$. A rival therefore
exists exactly for $u<K$ with $u^2\ne K$, and if it exists it is unique. This need not
identify the actual response fraction even with exact external prevalence information.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise II.2, p. 265, describes a finite source mixture.
Proved here: the calibration reflection and its physical range for two normalized survey waves.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem middle_reply_share_reflection (a b c A B : ℝ) (rates : 0 < a ∧ a < b ∧ b < c)
    (mass : 0 < A ∧ 0 < B) :
    let I := Ioo (0:ℝ) (1/c); let U := fun t : ℝ => (1-a*t)/(1-c*t)
    let P := fun t : ℝ => 1/(1+A*(1-b*t)/(1-a*t)+B*(1-b*t)/(1-c*t))
    let K := A*(b-a)/(B*(c-b))
    ∀ t∈I,((∃ s∈I,s≠t ∧ P s=P t) ↔ U t<K ∧ (U t)^2≠K) ∧
      (∀ s∈I,s≠t → (P s=P t ↔ U s=K/U t)) := by
  intro I U P K; obtain ⟨ap,ab,bc⟩ := rates; obtain ⟨Ap,Bp⟩ := mass
  have cp := ap.trans (ab.trans bc); have bp := ap.trans ab
  have ok t (h : t∈I) : 0<1-c*t ∧ 0<1-b*t ∧ 0<1-a*t := by
    have v := (lt_div_iff₀ cp).mp h.2; have x := h.1
    refine ⟨by nlinarith only [v],by nlinarith only [v,mul_pos (sub_pos.mpr bc) x],?_⟩
    nlinarith only [v,mul_pos (sub_pos.mpr (ab.trans bc)) x]
  have big t (h : t∈I) : 1<U t := (one_lt_div (ok t h).1).mpr (by
    nlinarith only [mul_pos (sub_pos.mpr (ab.trans bc)) h.1])
  have inj : Set.InjOn U I := by
    intro x hx y hy eq; have h := (div_eq_div_iff (ok x hx).1.ne' (ok y hy).1.ne').mp eq
    apply mul_left_cancel₀ (sub_pos.mpr (ab.trans bc)).ne'; linear_combination h
  have onto u (uu : 1<u) : ∃ t∈I,U t=u := by
    have d : 0<c*u-a := by nlinarith only [mul_pos cp (sub_pos.mpr uu),ab,bc]
    let t := (u-1)/(c*u-a)
    have bound : t<1/c := (div_lt_div_iff₀ d cp).mpr (by nlinarith only [ab,bc])
    have h : t∈I := ⟨div_pos (sub_pos.mpr uu) d,bound⟩
    have tval : t*(c*u-a)=u-1 := div_mul_cancel₀ _ d.ne'
    refine ⟨t,h,(div_eq_iff (ok t h).1.ne').mpr ?_⟩; linear_combination tval
  let k := (b-a)/(c-a); have den := sub_pos.mpr (ab.trans bc)
  have kval : k*(c-a)=b-a := div_mul_cancel₀ _ den.ne'
  have Kval : K*(B*(c-b))=A*(b-a) := div_mul_cancel₀ _ (mul_pos Bp (sub_pos.mpr bc)).ne'
  let F := fun u : ℝ => 1+A*(1-k+k/u)+B*((1-k)*u+k)
  have form t (h : t∈I) : P t=1/F (U t) := by
    obtain ⟨dc,db,da⟩ := ok t h
    have linear : 1-b*t=(1-k)*(1-a*t)+k*(1-c*t) := by linear_combination t*kval
    have resolve (l v q : ℝ) (hl : 0<l) (hq : 0<q) (e : v=(1-k)*l+k*q) :
        A*v/l+B*v/q=A*(1-k+k/(l/q))+B*((1-k)*(l/q)+k) := by
      rw [e]; field_simp [hl.ne',hq.ne']
    dsimp only [P,F,U]; rw [add_assoc,add_assoc,resolve _ _ _ da dc linear]
  have pair s (hs : s∈I) t (ht : t∈I) (ne : s≠t) : P s=P t ↔ U s*U t=K := by
    rw [form s hs,form t ht,one_div,one_div,inv_inj]; let x := U s; let y := U t
    have xp : 0<x := zero_lt_one.trans (big s hs); have yp : 0<y := zero_lt_one.trans (big t ht)
    have xy : x≠y := fun eq => ne (inj hs ht eq)
    have form2 (v z : ℝ) (pv : 0<v) (pz : 0<z) :
        (F v-F z)*(v*z)=(v-z)*(B*(1-k)*(v*z)-A*k) := by
      dsimp only [F]; field_simp [pv.ne',pz.ne']; ring
    have fac : (F x-F y)*(x*y)*(c-a)=(x-y)*(B*(c-b))*(x*y-K) := by
      rw [form2 _ _ xp yp]; linear_combination -(x-y)*(B*x*y+A)*kval+(x-y)*Kval
    have coef := mul_ne_zero (sub_ne_zero.mpr xy) (mul_pos Bp (sub_pos.mpr bc)).ne'
    constructor
    · intro e; change F x=F y at e; rw [e,sub_self,zero_mul,zero_mul] at fac
      exact sub_eq_zero.mp ((mul_eq_zero.mp fac.symm).resolve_left coef)
    · intro e; change x*y=K at e; rw [show x*y-K=0 from sub_eq_zero.mpr e,mul_zero] at fac
      have cancel := (mul_eq_zero.mp fac).resolve_right den.ne'
      exact sub_eq_zero.mp ((mul_eq_zero.mp cancel).resolve_right (mul_pos xp yp).ne')
  intro t ti; have tu := big t ti; have tp := zero_lt_one.trans tu
  have reflect s (si : s∈I) (st : s≠t) : P s=P t ↔ U s=K/U t :=
    (pair s si t ti st).trans (eq_div_iff tp.ne').symm
  refine ⟨⟨?_,?_⟩,reflect⟩
  · rintro ⟨s,si,st,e⟩; have prod := (pair s si t ti st).mp e
    refine ⟨by nlinarith only [prod,mul_pos (sub_pos.mpr (big s si)) tp],?_⟩
    intro same; have eq : U s=U t := by apply mul_right_cancel₀ tp.ne'; nlinarith only [prod,same]
    exact st (inj si ti eq)
  · rintro ⟨cap,neq⟩; obtain ⟨s,si,eq⟩ := onto _ ((one_lt_div tp).mpr cap)
    have ne : s≠t := by rintro rfl; exact neq (by nlinarith only [(eq_div_iff tp.ne').mp eq])
    exact ⟨s,si,ne,(reflect s si ne).mpr eq⟩

end InformationTheory
