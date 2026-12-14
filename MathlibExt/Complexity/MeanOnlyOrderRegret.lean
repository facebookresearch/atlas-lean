/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Finset

private theorem chordLow (x j d : ℝ) (hx : x ≤ 1) (jx : j ≤ x) (hd : d ≤ 1) :
    (1-j)*(|d-x|-|d-j|)≤(x-j)*(1+j-2*d) := by
  rcases le_total d j with l|g
  · rw [abs_of_nonpos (sub_nonpos.mpr (l.trans jx)),abs_of_nonpos (sub_nonpos.mpr l)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr jx) (sub_nonneg.mpr l)]
  rcases le_total d x with h|k
  · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonneg (sub_nonneg.mpr g)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr g)]
  · rw [abs_of_nonneg (sub_nonneg.mpr k),abs_of_nonneg (sub_nonneg.mpr g)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr jx)]

private theorem chordHi (x j d : ℝ) (px : 0 ≤ x) (xj : x ≤ j) (pd : 0 ≤ d) :
    j*(|d-x|-|d-j|)≤(j-x)*(2*d-j) := by
  have h := chordLow (1-x) (1-j) (1-d) (by linarith) (by linarith) (by linarith)
  rw [show 1-d-(1-x)= -(d-x) by ring,show 1-d-(1-j)= -(d-j) by ring,abs_neg,abs_neg] at h
  linarith only [h]

/-- **Two adversarial demand laws certify the optimal order only up to a sharp mean boundary.**
Demand lies between zero and one and the mean is known. A fixed stock level pays one
per unit of shortage or surplus; measure regret against a stock level chosen with the
full demand law in hand. Parameterize the mean by $m=2x/(1+x)^2$, $0<x<1$. Two demand
laws suggest the same robust bill $V=x(1-2m)$ at stock $x$: demand on the endpoints,
and demand on zero and $2x/(1+x)$. These two laws rule out every *other* stock at that
bill. But does the proposed stock protect against all laws of the given mean? It does
exactly when $1-4x+x^2-2x^3\ge0$. Beyond that boundary no order can guarantee the
proposed bill: a third law, with a small positive lower demand rather than zero, breaks
the two-scenario certificate. The support test below ranges over all finite demand
laws and all comparison orders, not just those three witnesses.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent demand tickets across
repetitions of the inventory experiment. The sharp boundary for two extremal demand scenarios
and the third-law obstruction are proved here. -/
theorem mean_only_order_regret (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    let m := 2*x/(1+x)^2; let V := x*(1-2*m)
    let ok := fun y => ∀ {I : Type} [Fintype I] (w d : I → ℝ),
      (∀ i,0≤w i ∧ d i∈Set.Icc (0:ℝ) 1) → (∑ i,w i)=1 → (∑ i,w i*d i)=m →
      ∀ j∈Set.Icc (0:ℝ) 1,(∑ i,w i*(|d i-y|-|d i-j|))≤V
    ∀ y∈Set.Icc (0:ℝ) 1,ok y ↔ y=x ∧ 0≤1-4*x+x^2-2*x^3 := by
  classical
  intro m V ok y hy
  have px := hx.1; have ux := hx.2; have den : 0<1+x := by linarith
  have id : m*(1+x)^2=2*x := div_mul_cancel₀ _ (sq_pos_of_pos den).ne'
  have pm : 0<m := div_pos (by positivity) (sq_pos_of_pos den)
  have mh : m<1/2 := (div_lt_iff₀ (sq_pos_of_pos den)).mpr (by
    nlinarith only [sq_pos_of_pos (sub_pos.mpr ux)])
  let h := 2*x/(1+x); have hf : h*(1+x)=2*x := div_mul_cancel₀ _ den.ne'
  have ph : 0<h := div_pos (by positivity) den; have uh : h<1 := (div_lt_one den).mpr (by linarith)
  have xh : x<h := (lt_div_iff₀ den).mpr (by nlinarith only [mul_pos px (sub_pos.mpr ux)])
  have mh1 : m*(1+x)=h := by apply mul_right_cancel₀ den.ne'; linarith only [id,hf]
  have sq : h^2=2*m*x := by
    calc _=h*(m*(1+x)) := by rw [mh1]; ring
         _=m*(h*(1+x)) := by ring
         _=_ := by rw [hf]; ring
  let c := 1-2*m-2*x+2*m*x
  have crit : 0≤c ↔ 0≤1-4*x+x^2-2*x^3 := by
    have eq : c*(1+x)^2=1-4*x+x^2-2*x^3 := by dsimp only [c]; linear_combination (2*x-2)*id
    rw [←eq]; exact (mul_nonneg_iff_of_pos_right (sq_pos_of_pos den)).symm
  constructor
  · intro bound
    have two (l u p j : ℝ) (pl : l∈Set.Icc (0:ℝ) 1) (pu : u∈Set.Icc (0:ℝ) 1)
        (pp : p∈Set.Icc (0:ℝ) 1) (avg : (1-p)*l+p*u=m) (bj : j∈Set.Icc (0:ℝ) 1) :
        (1-p)*(|l-y|-|l-j|)+p*(|u-y|-|u-j|)≤V := by
      let w := fun i : Bool => if i then p else 1-p; let d := fun i : Bool => if i then u else l
      have q := bound w d (by intro i; cases i <;> simp [w,d,pl,pu,pp.1,pp.2])
        (by simp [w]) (by simpa [w,d,Fintype.sum_bool,add_comm] using avg) j bj
      simpa [w,d,Fintype.sum_bool,add_comm] using q
    have zero : (0:ℝ)∈Set.Icc 0 1 := ⟨le_rfl,by norm_num⟩
    have one : (1:ℝ)∈Set.Icc 0 1 := ⟨by norm_num,le_rfl⟩
    have cap := two 0 1 m 0 zero one ⟨pm.le,by linarith⟩ (by ring) zero
    simp only [zero_sub,abs_neg,abs_of_nonneg hy.1,sub_self,abs_zero,sub_zero,
      abs_of_nonneg (sub_nonneg.mpr hy.2),abs_one] at cap
    have low : y≤x := by
      dsimp only [V] at cap; by_contra! lt
      nlinarith only [cap,mul_pos (sub_pos.mpr lt) (show 0<1-2*m by linarith)]
    let p := 1/(1+x); have pp : 0<p := div_pos zero_lt_one den
    have p1 : p<1 := (div_lt_one den).mpr (by linarith)
    have half : 1/2<p := (lt_div_iff₀ den).mpr (by linarith)
    have prod : p*h=m := by rw [←mh1]; dsimp only [p]; field_simp
    have q := two 0 h p h zero ⟨ph.le,uh.le⟩ ⟨pp.le,p1.le⟩ (by simpa using prod) ⟨ph.le,uh.le⟩
    have eq : (2*p-1)*(h-x)=V := by dsimp only [p,h,V,m]; field_simp; ring
    simp only [zero_sub,abs_neg,abs_of_nonneg hy.1,abs_of_pos ph,sub_self,abs_zero,sub_zero,
      abs_of_nonneg (sub_nonneg.mpr (low.trans xh.le))] at q
    have xy : y=x := by
      apply le_antisymm low; by_contra! lt
      nlinarith only [eq,q,mul_pos (by linarith : 0<2*p-1) (sub_pos.mpr lt)]
    refine ⟨xy,crit.mp ?_⟩; subst y
    by_contra! neg; let j := min (min x m) (-c)/2
    have pj : 0<j := half_pos (lt_min (lt_min px pm) (neg_pos.mpr neg))
    have cut := half_lt_self (lt_min (lt_min px pm) (neg_pos.mpr neg))
    have jx : j<x := cut.trans_le ((min_le_left ..).trans (min_le_left ..))
    have jm : j<m := cut.trans_le ((min_le_left ..).trans (min_le_right ..))
    have jc : j< -c := cut.trans_le (min_le_right ..); have ju := jx.trans ux
    let b := (m-j)/(1-j); have be : b*(1-j)=m-j := div_mul_cancel₀ _ (sub_pos.mpr ju).ne'
    have jb : b∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr jm.le) (sub_nonneg.mpr ju.le),
      (div_le_one (sub_pos.mpr ju)).mpr (by linarith)⟩
    have get := two j 1 b j ⟨pj.le,ju.le⟩ one jb (by linarith only [be]) ⟨pj.le,ju.le⟩
    simp only [sub_self,abs_zero,sub_zero,abs_of_nonpos (sub_nonpos.mpr jx.le),
      abs_of_nonneg (sub_nonneg.mpr ux.le),abs_of_nonneg (sub_nonneg.mpr ju.le)] at get
    have big := mul_le_mul_of_nonneg_right get (sub_nonneg.mpr ju.le)
    dsimp only [c] at jc; dsimp only [V] at big
    nlinarith only [big,mul_neg_of_pos_of_neg pj (show c+j<0 by linarith only [jc]),
      congrArg (fun t : ℝ => (x-j)*t) be]
  · rintro ⟨he,condition⟩; subst y; intro I _ w d box unit avg j bj
    have cc := crit.mpr condition
    let loss := fun i => |d i-x|-|d i-j|
    rcases le_total j x with l|r
    · have U := sum_le_sum (s:=univ) (fun i _ =>
        mul_le_mul_of_nonneg_left (chordLow x j (d i) ux.le l (box i).2.2) (box i).1)
      have lhs : (1-j)*(∑ i,w i*loss i)=∑ i,w i*((1-j)*loss i) := by
        rw [mul_sum]; apply sum_congr rfl; intro i _; ring
      have rhs : (∑ i,w i*((x-j)*(1+j-2*d i)))=(x-j)*(1+j-2*m) := by
        have eq i : w i*((x-j)*(1+j-2*d i))=(x-j)*((1+j)*w i-2*(w i*d i)) := by ring
        simp_rw [eq]; rw [←mul_sum,sum_sub_distrib,←mul_sum,←mul_sum,unit,avg,mul_one]
      rw [←lhs,rhs] at U; apply (mul_le_mul_iff_right₀ (sub_pos.mpr (l.trans_lt ux))).mp
      dsimp only [c] at cc; dsimp only [V]; change (1-j)*(∑ i,w i*loss i)≤_
      nlinarith only [U,mul_nonneg bj.1 (show 0≤c+j from add_nonneg cc bj.1)]
    · have U := sum_le_sum (s:=univ) (fun i _ =>
        mul_le_mul_of_nonneg_left (chordHi x j (d i) px.le r (box i).2.1) (box i).1)
      have lhs : j*(∑ i,w i*loss i)=∑ i,w i*(j*loss i) := by
        rw [mul_sum]; apply sum_congr rfl; intro i _; ring
      have rhs : (∑ i,w i*((j-x)*(2*d i-j)))=(j-x)*(2*m-j) := by
        have eq i : w i*((j-x)*(2*d i-j))=(j-x)*(2*(w i*d i)-w i*j) := by ring
        simp_rw [eq]; rw [←mul_sum,sum_sub_distrib,←mul_sum,←sum_mul,unit,avg,one_mul]
      rw [←lhs,rhs] at U; apply (mul_le_mul_iff_right₀ (px.trans_le r)).mp
      change j*(∑ i,w i*loss i)≤j*V; dsimp only [V]
      nlinarith only [sq_nonneg (j-h),sq,congrArg (fun q : ℝ => q*j) mh1,U]

end MathlibExt.Probability
