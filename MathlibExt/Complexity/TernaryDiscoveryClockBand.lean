/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Collision constrains the mean time to a second distinct ternary label.**
Draw iid labels with three positive probabilities. The expected sample size needed
to have seen two distinct labels is one plus the average geometric wait after the
initial draw. Fix pair collision strictly above one half, or equivalently fix the
second elementary symmetric sum $e$ strictly below $1/4$. The discovery-time window
is open at its lower endpoint and closed at its upper one. Only a source with equal
smaller masses attains the upper endpoint.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes finite full-support iid sampling. The
ternary discovery-time range and inverse are proved here. -/
theorem ternary_discovery_clock_band (e : ℝ) (pe : 0 < e) (cap : e < 1 / 4) :
    let l := 2*(1-sqrt (1-3*e))/3; let h := (1-sqrt (1-4*e))/2
    let P := fun t : ℝ => e-t*(1-t); let J := fun t : ℝ => (1-t)*P t
    let T := fun t : ℝ => (1+e)/(e-J t)-2
    let D := fun a b c : ℝ => 1+a/(1-a)+b/(1-b)+c/(1-c)
    let fit := fun a b c : ℝ => 0<c ∧ c≤b ∧ b≤a ∧ a+b+c=1 ∧ a*b+a*c+b*c=e
    0<l ∧ l<h ∧ h<1/2 ∧ StrictAntiOn T (Icc l h) ∧
      (∀ y : ℝ,(∃ a b c,fit a b c ∧ D a b c=y) ↔ y∈Ioc (T h) (T l)) ∧
      ∀ a b c,fit a b c → (D a b c=T l ↔ b=c) := by
  intro l h P J T D fit
  have s3 := sq_sqrt (show 0≤1-3*e by linarith only [cap])
  have s4 := sq_sqrt (show 0≤1-4*e by linarith only [cap])
  have a3 := sqrt_pos.mpr (show 0<1-3*e by linarith only [cap])
  have a4 := sqrt_pos.mpr (show 0<1-4*e by linarith only [cap])
  have low : 0<l := by dsimp only [l]; nlinarith only [pe,s3,sq_nonneg (sqrt (1-3*e)-1)]
  have high : h<1/2 := by dsimp only [h]; linarith only [a4]
  have small : l<1/2 := by dsimp only [l]; nlinarith only [s3,cap,a3,sq_nonneg (sqrt (1-3*e)-1/4)]
  have pL : P l=l^2/4 := by dsimp only [P,l]; linear_combination s3/3
  have pH : P h=0 := by dsimp only [P,h]; linear_combination s4/4
  have diff t u : P t-P u=(u-t)*(1-t-u) := by dsimp only [P]; ring
  have order : l<h := by
    by_contra! no; have d := diff l h; rw [pL,pH] at d
    nlinarith only [d,sq_pos_of_pos low,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr no)
        (by linarith only [high,small] : 0≤1-l-h)]
  have pq t (ht : t∈Icc l h) : 0≤P t ∧ P t≤t^2/4 := by
    have d := diff t h; rw [pH] at d; have g := diff l t; rw [pL] at g
    refine ⟨by nlinarith only [d,mul_nonneg (sub_nonneg.mpr ht.2) (show 0≤1-t-h
        by linarith only [ht.2,high])],?_⟩
    nlinarith only [g,mul_nonneg (sub_nonneg.mpr ht.1) (show 0≤1-l-t by linarith only
        [small,ht.2,high]),
      mul_nonneg (sub_nonneg.mpr ht.1) (show 0≤l+t by linarith only [low,ht.1])]
  have den t (ht : t∈Icc l h) : 0<e-J t := by
    have pt := low.trans_le ht.1; have q := (pq t ht).1
    have formula : e-J t=t*(1-t)+t*P t := by dsimp only [J,P]; ring
    rw [formula]
    exact add_pos_of_pos_of_nonneg (mul_pos pt (by linarith only [ht.2,high])) (mul_nonneg pt.le q)
  have mono : StrictAntiOn T (Icc l h) := by
    intro x hx y hy xy; have g : P y<P x := by
      have d := diff x y
      nlinarith only [d,mul_pos (sub_pos.mpr xy) (show 0<1-x-y by linarith only [hx.2,hy.2,high])]
    have r : J y<J x := by
      dsimp only [J]
      exact mul_lt_mul' (by linarith only [xy]) g (pq y hy).1 (by linarith only [hx.2,high])
    dsimp only [T]
    rw [sub_lt_sub_iff_right]; exact div_lt_div_of_pos_left (by positivity) (den x hx)
        (by linarith only [r])
  have cont : ContinuousOn T (Icc l h) := by
    apply ContinuousOn.sub _ continuousOn_const
    apply ContinuousOn.div continuousOn_const (by dsimp only [J,P]; fun_prop)
    exact fun x hx => (den x hx).ne'
  have calcD a b c (f : fit a b c) : D a b c=T (b+c) := by
    obtain ⟨pc,cb,ba,mass,q⟩ := f; have pb := pc.trans_le cb; have pa := pb.trans_le ba
    have sum : a=1-b-c := by linarith only [mass]
    have db : 0<1-b := by linarith only [mass,pa,pc]
    have dc : 0<1-c := by linarith only [mass,pa,pb]
    have da : 0<1-a := by linarith only [mass,pb,pc]
    have eqD : e-J (b+c)=(1-a)*(1-b)*(1-c) := by
      dsimp only [J,P]; rw [←q,sum]; ring
    dsimp only [D,T]; rw [eqD]; field_simp [da.ne',db.ne',dc.ne']; rw [←q,sum]; ring
  have extract a b c (f : fit a b c) : let t := b+c; t∈Ico l h ∧ a=1-t ∧
      b=(t+sqrt (t^2-4*P t))/2 ∧ c=(t-sqrt (t^2-4*P t))/2 := by
    intro t; obtain ⟨pc,cb,ba,mass,q⟩ := f; have pb := pc.trans_le cb; have pa := pb.trans_le ba
    have t0 : 0<t := add_pos pb pc
    have d : a=1-t := by dsimp only [t]; linarith only [mass]
    have half : t<1/2 := by
      dsimp only [t]; nlinarith only [q,cap,congrArg (fun z : ℝ => z^2) mass,
      mul_nonneg pb.le (sub_nonneg.mpr ba),mul_nonneg pc.le (sub_nonneg.mpr (cb.trans ba)),mass]
    have bc : P t=b*c := by dsimp only [P,t]; rw [←q]; linear_combination (b+c)*mass
    have gt : t<h := by
      by_contra! no; have d0 := diff t h; rw [bc,pH] at d0
      nlinarith only [d0,mul_pos pb pc,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr no)
          (show 0≤1-t-h by linarith only [half,high])]
    have ge : l≤t := by
      by_contra! no; have d0 := diff t l; rw [bc,pL] at d0
      have le : b*c≤t^2/4 := by dsimp only [t]; nlinarith only [sq_nonneg (b-c)]
      nlinarith only [d0,le,mul_pos (sub_pos.mpr no) (show 0<1-t-l by linarith only [small,half]),
        mul_pos (sub_pos.mpr no) (add_pos t0 low)]
    have disc : t^2-4*P t=(b-c)^2 := by rw [bc]; dsimp only [t]; ring
    rw [disc,sqrt_sq (sub_nonneg.mpr cb)]; dsimp only [t]; exact ⟨⟨ge,gt⟩,d,by ring,by ring⟩
  refine ⟨low,order,high,mono,fun y => ⟨?_,?_⟩,?_⟩
  · rintro ⟨a,b,c,f,rfl⟩; rw [calcD _ _ _ f]; have ht := (extract _ _ _ f).1
    exact ⟨mono ⟨ht.1,ht.2.le⟩ ⟨order.le,le_rfl⟩ ht.2,mono.antitoneOn ⟨le_rfl,
        order.le⟩ ⟨ht.1,ht.2.le⟩ ht.1⟩
  · intro hy
    obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' order.le cont (show y∈Icc (T h) (T l)
        from ⟨hy.1.le,hy.2⟩)
    have lt : t<h := lt_of_le_of_ne ht.2 (by rintro rfl; linarith only [eq,hy.1])
    let z := sqrt (t^2-4*P t); have sq : z^2=t^2-4*P t := sq_sqrt (by linarith only [(pq t ht).2])
    have pz : 0≤z := sqrt_nonneg _; have pp : 0<P t := by
      have d := diff t h
      rw [pH] at d; nlinarith only [d,mul_pos (sub_pos.mpr lt) (show 0<1-t-h by linarith only
          [lt,high])]
    let b := (t+z)/2; let c := (t-z)/2; have t0 := low.trans_le ht.1
    have pc : 0<c := by
      dsimp only [c]
      by_contra! no; nlinarith only [sq,pp,mul_nonneg (by linarith only [no] : 0≤z-t)
          (add_nonneg pz t0.le)]
    have cb : c≤b := by dsimp only [b,c]; linarith only [pz]
    have mass : b+c=t := by dsimp only [b,c]; ring
    have prod : b*c=P t := by dsimp only [b,c]; linear_combination -sq/4
    have f : fit (1-t) b c := ⟨pc,cb,by linarith only [mass,pc,lt,high],by linarith only
        [mass],by dsimp only [P] at prod; linear_combination (1-t)*mass+prod⟩
    exact ⟨_,_,_,f,(calcD _ _ _ f).trans (by rw [mass,eq])⟩
  · intro a b c f; obtain ⟨ht,_,bp,cp⟩ := extract a b c f
    have t0 := low.trans_le ht.1; rw [calcD _ _ _ f]
    have prod : P (b+c)=b*c := by
      dsimp only [P]; rw [←f.2.2.2.2]; linear_combination (b+c)*f.2.2.2.1
    constructor
    · intro e; have t := mono.injOn ⟨ht.1,ht.2.le⟩ ⟨le_rfl,order.le⟩ e
      rw [t,pL,show l^2-4*(l^2/4)=0 by ring,sqrt_zero] at bp cp; linarith only [bp,cp]
    · intro e; have V : P (b+c)=(b+c)^2/4 := by rw [prod,e]; ring
      have f0 := diff l (b+c); rw [pL,V] at f0
      have t : b+c=l := by
        by_contra! ne; have gt := lt_of_le_of_ne ht.1 (Ne.symm ne)
        have hp : 0<1-l-(b+c) := by linarith only [small,ht.2,high]
        nlinarith only [f0,mul_pos (sub_pos.mpr gt) hp,
          mul_pos (sub_pos.mpr gt) (add_pos t0 low)]
      rw [t]

end MathlibExt.Probability
