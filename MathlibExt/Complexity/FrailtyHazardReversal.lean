/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **A common rate increase can produce an arbitrarily deep marginal hazard reversal.**
A population has two unobserved exponential rates, $1$ and $1+k$, with a positive
weight on each. Speeding both by the same $c>1$ replaces baseline survival $S(t)$ by
$S(ct)$. For any positive target there is a mixture and a positive inspection time
$u$ at which the marginal hazard ratio is smaller than both one and the target.
At time zero the ratio is $c$; at $cu$ it exceeds one again. Nevertheless accelerated
survival is strictly below baseline survival for every positive time.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive finite reference law. The
arbitrarily deep hazard-ratio reversal in a mixture of two exponential clocks is proved here. -/
theorem frailty_hazard_reversal (c e : ℝ) (hc : 1 < c) (he : 0 < e) :
    ∃ k>0,∃ p∈Set.Ioo (0:ℝ) 1, ∃ u>0,
      let S := fun z : ℝ => (1-p)*exp (-z)+p*exp (-(1+k)*z)
      let h := fun z => -deriv S z/S z
      let R := fun z => c*h (c*z)/h z
      R 0=c ∧ R u<min 1 e ∧ 1<R (c*u) ∧ (∀ z>0,S (c*z)<S z) ∧
        (∃ z∈Set.Ioo 0 u,R z=1) ∧ ∃ z∈Set.Ioo u (c*u),R z=1 := by
  let eps := min 1 e; have pe : 0<eps := lt_min zero_lt_one he
  let k := 4*c/eps+1; have cp := zero_lt_one.trans hc
  have pk : 0<k := by dsimp only [k]; positivity
  let A := 2+k+k/(c-1); have pg := sub_pos.mpr hc
  have aK : k<A := by dsimp only [A]; linarith only [div_pos pk pg]
  have aG : k/(c-1)<A := by dsimp only [A]; linarith only [pk]
  have pa : 1<A := by dsimp only [A]; linarith only [pk,div_pos pk pg]
  let u := 2*log A/(k*(c-1)); let s := (c+1)*u/2
  have pu : 0<u := div_pos (mul_pos (by norm_num) (log_pos pa)) (mul_pos pk pg)
  let M := exp (k*s); let p := M/(1+M); have pm : 0<M := exp_pos _
  have pp : 0<p := div_pos pm (by positivity)
  have p1 : p<1 := (div_lt_one (by positivity : 0<1+M)).mpr (by linarith)
  refine ⟨k,pk,p,⟨pp,p1⟩,u,pu,?_⟩; intro S h R
  let H := fun z => 1+k/(1+exp (k*(z-s)))
  have id z : h z=H z := by
    have a := (hasDerivAt_id z).neg.exp.const_mul (1-p)
    have b := ((hasDerivAt_id z).const_mul (-(1+k))).exp.const_mul p
    have d := (a.add b).deriv; dsimp only [h]; rw [show deriv S z=_ from d]
    dsimp only [S,H,Pi.neg_apply,id_eq,neg_one_mul,mul_one]; rw [show -(1+k)*z= -z+ -(k*z) by ring,
      exp_add,exp_neg (k*z),show k*(z-s)=k*z-k*s by ring,exp_sub]
    change _=1+k/(1+exp (k*z)/M); dsimp only [p]
    have nz : exp (k*z)+M≠0 := (add_pos (exp_pos _) pm).ne'
    have rat : k/(1+exp (k*z)/M)=k*M/(M+exp (k*z)) := by
      field_simp [pm.ne',(add_pos pm (exp_pos _)).ne']
    rw [rat]; have one : 1-M/(1+M)=1/(1+M) := by field_simp; ring
    rw [one]
    field_simp [pm.ne',(exp_pos (k*z)).ne',(exp_pos (-z)).ne',nz,
      (add_pos pm (exp_pos (k*z))).ne',show 1+M≠0 by positivity]; ring
  have gt z : 1<H z := by
    dsimp only [H]; linarith only [div_pos pk (by positivity : 0<1+exp (k*(z-s)))]
  have zero : R 0=c := by
    dsimp only [R]; rw [mul_zero,id,mul_div_cancel_right₀ _ (zero_lt_one.trans (gt _)).ne']
  have step : k*(c*u-s)=log A := by dsimp only [s,u]; field_simp [pk.ne',pg.ne']; ring
  have first : exp (k*(u-s))=1/A := by
    rw [show k*(u-s)= -(k*(c*u-s)) by dsimp only [s]; ring,step,exp_neg,
      exp_log (zero_lt_one.trans pa)]; ring
  have second : exp (k*(c*u-s))=A := by rw [step,exp_log (zero_lt_one.trans pa)]
  have half : k/2<H u := by
    dsimp only [H]; rw [first]; have a1 := (one_div_lt_one_div_of_lt zero_lt_one pa)
    have nz : 0<1+1/A := by positivity
    have v : k/2≤k/(1+1/A) := div_le_div_of_nonneg_left pk.le nz (by linarith only [a1]); linarith
  have bound : H (c*u)<2 ∧ H (c*u)<c := by
    dsimp only [H]; rw [second]; have d : 0<1+A := by linarith
    have v := (div_lt_one d).mpr (by linarith only [aK] : k<1+A)
    have z := (div_lt_iff₀ d).mpr (by nlinarith only [(div_lt_iff₀ pg).mp aG,pg] : k<(c-1)*(1+A))
    constructor <;> linarith
  have dip : R u<eps := by
    dsimp only [R]; rw [id,id]; apply (div_lt_iff₀ (zero_lt_one.trans (gt u))).mpr
    have cost : eps*k=4*c+eps := by dsimp only [k]; field_simp [pe.ne']
    linarith only [mul_lt_mul_of_pos_left bound.1 cp,mul_lt_mul_of_pos_left half pe,cost,pe]
  have returnH : 1<R (c*u) := by
    dsimp only [R]; rw [id,id]; apply (one_lt_div (zero_lt_one.trans (gt _))).mpr
    linarith only [bound.2,mul_lt_mul_of_pos_left (gt (c*(c*u))) cp]
  have hd z : R z=c*H (c*z)/H z := by dsimp only [R]; rw [id,id]
  have rc : Continuous R := by
    rw [funext hd]; have hh : Continuous H := by
      apply continuous_const.add; apply continuous_const.div (by fun_prop); intro z; positivity
    apply Continuous.div (continuous_const.mul (hh.comp (continuous_const.mul continuous_id))) hh
    exact fun z => (zero_lt_one.trans (gt z)).ne'
  have inside := dip.trans_le (min_le_left 1 e); have init := hc.trans_eq zero.symm
  have after : u<c*u := by linarith only [mul_lt_mul_of_pos_right hc pu]
  refine ⟨zero,dip,returnH,?_,?_,?_⟩
  · intro z pz; dsimp only [S]; apply add_lt_add
    · apply mul_lt_mul_of_pos_left _ (sub_pos.mpr p1); apply exp_lt_exp.mpr
      nlinarith only [mul_lt_mul_of_pos_right hc pz]
    · apply mul_lt_mul_of_pos_left _ pp; apply exp_lt_exp.mpr
      nlinarith only [mul_lt_mul_of_neg_left (mul_lt_mul_of_pos_right hc pz)
        (by linarith : -(1+k)<0)]
  · obtain ⟨z,hz,hit⟩ := intermediate_value_Icc' pu.le rc.continuousOn ⟨inside.le,init.le⟩
    exact ⟨z,⟨hz.1.lt_of_ne (by rintro rfl; linarith),hz.2.lt_of_ne (by rintro rfl; linarith)⟩,hit⟩
  · obtain ⟨z,hz,hit⟩ := intermediate_value_Icc after.le rc.continuousOn ⟨inside.le,returnH.le⟩
    exact ⟨z,⟨hz.1.lt_of_ne (by rintro rfl; linarith),hz.2.lt_of_ne (by rintro rfl; linarith)⟩,hit⟩

end MathlibExt.Probability
