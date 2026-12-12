/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

private theorem hazardDerivative (a b x : ℝ) :
    HasDerivAt (fun t : ℝ => exp (-a*t)+exp (b*t)) (b*exp (b*x)-a*exp (-a*x)) x := by
  have f : HasDerivAt (fun t : ℝ => -a*t) (-a) x := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul (-a)
  have g : HasDerivAt (fun t : ℝ => b*t) b x := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul b
  convert f.exp.add g.exp using 1; ring

private theorem hazardRoot (a b : ℝ) (pa : 0 < a) (pb : 0 < b) :
    let F := fun x : ℝ => exp (-a*x)+exp (b*x)
    (∃ x>0,F x=2) ↔ b<a ∧ ∃! x,0<x ∧ F x=2 := by
  intro F
  have f0 : F 0=2 := by simp [F]; norm_num
  have df x : HasDerivAt F (b*exp (b*x)-a*exp (-a*x)) x := hazardDerivative a b x
  have sign x : (0<b*exp (b*x)-a*exp (-a*x) ↔ log (a/b)<(a+b)*x) ∧
      (b*exp (b*x)-a*exp (-a*x)<0 ↔ (a+b)*x<log (a/b)) := by
    have e : a*exp (-a*x)/(b*exp (b*x))=exp (log (a/b)-(a+b)*x) := by
      rw [exp_sub,exp_log (div_pos pa pb),show (a+b)*x=a*x+b*x by ring,exp_add,
        show -a*x= -(a*x) by ring,exp_neg]; field_simp [pb.ne']
    have den := mul_pos pb (exp_pos (b*x))
    constructor
    · rw [sub_pos,←div_lt_one den,e,exp_lt_one_iff,sub_neg]
    · rw [sub_neg,←one_lt_div den,e,one_lt_exp_iff,sub_pos]
  have ct : Continuous F := by dsimp only [F]; fun_prop
  constructor
  · rintro ⟨u,pu,hit⟩
    have ba : b<a := by
      by_contra! h
      have hlog : log (a/b)≤0 := log_nonpos (div_nonneg pa.le pb.le) ((div_le_one pb).mpr h)
      have inc : StrictMonoOn F (Ici 0) :=
        strictMonoOn_of_deriv_pos (convex_Ici _) ct.continuousOn (by
        intro x hx; rw [interior_Ici] at hx; rw [(df x).deriv]; exact (sign x).1.mpr
          (hlog.trans_lt (mul_pos (add_pos pa pb) hx)))
      have v := inc (show 0∈Ici (0:ℝ) from le_rfl) pu.le pu; linarith only [v,hit,f0]
    let k := log (a/b)/(a+b)
    have pk : 0<k := div_pos (log_pos ((one_lt_div pb).mpr ba)) (add_pos pa pb)
    have dec : StrictAntiOn F (Icc 0 k) :=
      strictAntiOn_of_deriv_neg (convex_Icc ..) ct.continuousOn (by
      intro x hx; rw [interior_Icc] at hx; rw [(df x).deriv]; apply (sign x).2.mpr
      have h := (lt_div_iff₀ (add_pos pa pb)).mp hx.2; linarith only [h])
    have inc : StrictMonoOn F (Ici k) :=
        strictMonoOn_of_deriv_pos (convex_Ici _) ct.continuousOn (by
      intro x hx; rw [interior_Ici] at hx; rw [(df x).deriv]; apply (sign x).1.mpr
      have h := (div_lt_iff₀ (add_pos pa pb)).mp hx; linarith only [h])
    have above x (px : 0<x) (h : F x=2) : k<x := by
      by_contra! l; have v := dec ⟨le_rfl,pk.le⟩ ⟨px.le,l⟩ px; linarith only [v,h,f0]
    exact ⟨ba,u,⟨pu,hit⟩,fun x h =>
      inc.injOn (above _ h.1 h.2).le (above _ pu hit).le (h.2.trans hit.symm)⟩
  · rintro ⟨_,x,h,_⟩; exact ⟨x,h⟩

/-- **A shifted Weibull tail is identified by three equally spaced log cumulative hazards.**
Write $y_i=\log(-\log S_i)$ at times $i=0,1,2$, and assume both successive increments
are positive. A Weibull tail starting strictly before the first observation has the form
$y_i=c+k\log(t+i)$ with age $t>0$, shape $k>0$ and unrestricted log coefficient $c$.
It fits exactly when the first increment exceeds the second. In that case all three
parameters are unique, including the age of the process at the first observation.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 10.24, p. 293, bounds the upper tail of a low-degree
product-space function by a stretched exponential above a specified threshold. Feasibility and
uniqueness of a shifted Weibull model from three finite positive cumulative hazards is proved
here. -/
theorem three_time_weibull_inverse (y a b : ℝ) (pa : 0 < a) (pb : 0 < b) :
    let fit := fun (k t c : ℝ) => 0<k ∧ 0<t ∧ c+k*log t=y ∧
      c+k*log (t+1)=y+a ∧ c+k*log (t+2)=y+a+b
    ((∃ k t c,fit k t c) ↔ b<a) ∧ ∀ k t c K T C,fit k t c → fit K T C → k=K ∧ t=T ∧ c=C := by
  intro fit; let F := fun x : ℝ => exp (-a*x)+exp (b*x)
  have f0 : F 0=2 := by simp [F]; norm_num
  have fromFit k t c (h : fit k t c) : F (1/k)=2 ∧ exp (-a*(1/k))=t/(t+1) := by
    obtain ⟨pk,pt,l,m,u⟩ := h
    have lm : -a*(1/k)=log t-log (t+1) := by field_simp [pk.ne']; linarith only [l,m]
    have mu : b*(1/k)=log (t+2)-log (t+1) := by field_simp [pk.ne']; linarith only [m,u]
    have e := exp_sub (log t) (log (t+1)); have p := exp_sub (log (t+2)) (log (t+1))
    rw [exp_log pt,exp_log (by positivity)] at e
    rw [exp_log (by positivity),exp_log (by positivity)] at p
    refine ⟨?_,lm ▸ e⟩; dsimp only [F]; rw [lm,mu,e,p]; field_simp; ring
  constructor
  · refine ⟨fun ⟨k,t,c,h⟩ => ((hazardRoot a b pa pb).mp
      ⟨1/k,one_div_pos.mpr h.1,(fromFit _ _ _ h).1⟩).1,?_⟩
    intro ba; let k := log (a/b)/(a+b)
    have pk : 0<k := div_pos (log_pos ((one_lt_div pb).mpr ba)) (add_pos pa pb)
    have dec : StrictAntiOn F (Icc 0 k) :=
      strictAntiOn_of_deriv_neg (convex_Icc ..) (by dsimp only [F]; fun_prop) (by
      intro x hx; rw [interior_Icc] at hx
      change deriv (fun v : ℝ => exp (-a*v)+exp (b*v)) x<0
      rw [(hazardDerivative a b x).deriv]
      have e := (lt_div_iff₀ (add_pos pa pb)).mp hx.2
      have ex := exp_lt_exp.mpr (show a*x+b*x<log (a/b) by linarith only [e])
      rw [exp_add,exp_log (div_pos pa pb),lt_div_iff₀ pb] at ex
      rw [sub_neg,show -a*x= -(a*x) by ring,exp_neg,←div_eq_mul_inv,lt_div_iff₀ (exp_pos _)]
      linarith only [ex])
    let T := k+log 3/b
    have lt : k<T := by dsimp only [T]; linarith only [div_pos (log_pos (by norm_num : (1:ℝ)<3)) pb]
    have endpt : 2<F T := by
      have v := exp_lt_exp.mpr (show log 3<b*T by
        dsimp only [T]; field_simp [pb.ne']; nlinarith only [mul_pos pk pb])
      rw [exp_log (by norm_num)] at v; dsimp only [F]; linarith only [v,exp_pos (-a*T)]
    have small := dec ⟨le_rfl,pk.le⟩ ⟨pk.le,le_rfl⟩ pk
    obtain ⟨u,hu,eq⟩ := intermediate_value_Icc lt.le (f := F) (by dsimp only [F]; fun_prop)
      ⟨show F k≤2 by linarith only [small,f0],endpt.le⟩
    have pu := pk.trans_le hu.1; let v := exp (-a*u); have pv : 0<v := exp_pos _
    have cap : v<1 := exp_lt_one_iff.mpr (by nlinarith only [mul_pos pa pu])
    let t := v/(1-v); have pt : 0<t := div_pos pv (sub_pos.mpr cap)
    have e : v=t/(t+1) := by dsimp only [t]; field_simp [(sub_pos.mpr cap).ne']; ring
    have f : exp (b*u)=(t+2)/(t+1) := by
      change v+exp (b*u)=2 at eq; rw [e] at eq; field_simp at eq ⊢; linarith only [eq]
    have l := congrArg log e; have m := congrArg log f
    dsimp only [v] at l; rw [log_exp,log_div pt.ne' (by positivity)] at l
    rw [log_exp,log_div (by positivity) (by positivity)] at m
    refine ⟨1/u,t,y-(1/u)*log t,one_div_pos.mpr pu,pt,by ring,?_,?_⟩ <;>
      field_simp [pu.ne'] <;> linarith only [l,m]
  · intro k t c K T C h h'; obtain ⟨pk,pt,eq,_,_⟩ := h; have pK := h'.1
    obtain ⟨z,hz,un⟩ := ((hazardRoot a b pa pb).mp ⟨1/K,one_div_pos.mpr pK,(fromFit _ _ _ h').1⟩).2
    have ku := un _ ⟨one_div_pos.mpr pk,(fromFit _ _ _ ⟨pk,pt,eq,‹_›,‹_›⟩).1⟩
    have Ku := un _ ⟨one_div_pos.mpr pK,(fromFit _ _ _ h').1⟩
    have same : k=K := by
      have v := ku.trans Ku.symm; field_simp [pk.ne',pK.ne'] at v; linarith only [v]
    have b1 := (fromFit _ _ _ ⟨pk,pt,eq,‹_›,‹_›⟩).2; have b2 := (fromFit _ _ _ h').2
    have tEq : t=T := by
      rw [same,b2] at b1
      have pT := h'.2.1; field_simp [show (t+1)≠0 by positivity,show (T+1)≠0 by positivity] at b1
      linarith only [b1]
    exact ⟨same,tEq,by rw [same,tEq] at eq; linarith only [eq,h'.2.2.1]⟩

end MathlibExt.Probability
