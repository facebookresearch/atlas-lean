/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **Delaying only the failure audit strictly enlarges the feasible prevalence interval.**
A stationary binary emitter has mean success probability $m$ strictly between zero and one.
At each tick an unobserved success probability persists with probability $r$ strictly between
zero and one and is otherwise independently redrawn. Let $0<v<1$ be its variance divided by
$m(1-m)$. Every such dispersion is possible: take the success probability to be $m$ plus
$\sqrt v$ times a centered Bernoulli variable of mean zero and variance $m(1-m)$.
After a success measure next-tick success $b$; after a failure measure success $d$ at lag
$n+2$, for a nonnegative integer $n$. For fixed $0<d<b<1$ the feasible means constitute one
open interval. Its upper endpoint $d/(1+d-b)$ never moves. Its lower endpoint is strictly
above $d$, and increasing the delay by one makes that previously excluded endpoint feasible.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.32, p. 181, considers a binary hidden-state process.
Proved here: the sharp prevalence interval and its strictly one-sided growth under unequal lags.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem unequal_lag_prevalence_window (b d : ℝ) (data : 0 < d ∧ d < b ∧ b < 1) :
    let U := d/(1+d-b)
    let fit := fun (n : ℕ) (m : ℝ) => m∈Ioo (0:ℝ) 1 ∧ ∃ v∈Ioo (0:ℝ) 1,∃ r∈Ioo (0:ℝ) 1,
      b=m+(1-m)*v*r ∧ d=m-m*v*r^(n+2)
    ∀ n : ℕ,∃ L∈Ioo d U,(∀ m,fit n m ↔ m∈Ioo L U) ∧ fit (n+1) L := by
  intro U fit n; obtain ⟨dp,db,bu⟩ := data
  have den : 0<1+d-b := by linarith
  have cal : U*(1+d-b)=d := div_mul_cancel₀ _ den.ne'
  have dU : d<U := (lt_div_iff₀ den).mpr (by nlinarith only [mul_pos dp (sub_pos.mpr db)])
  have Ub : U<b := (div_lt_iff₀ den).mpr (by
    nlinarith only [mul_pos (sub_pos.mpr db) (sub_pos.mpr bu)])
  let X := fun m : ℝ => (b-m)/(1-m); let Y := fun m : ℝ => (m-d)/m
  have xb m (h : m∈Icc d U) : X m∈Ioo (0:ℝ) 1 := by
    have mb := lt_of_le_of_lt h.2 Ub; dsimp only [X]
    exact ⟨div_pos (sub_pos.mpr mb) (by linarith),(div_lt_one (by linarith)).mpr (by linarith)⟩
  have cmp m (p : 0<m) (u : m<1) : (Y m<X m ↔ m<U) ∧ (Y m=X m ↔ m=U) := by
    dsimp only [Y,X]
    rw [div_lt_div_iff₀ p (sub_pos.mpr u),div_eq_div_iff p.ne' (sub_ne_zero.mpr u.ne')]
    constructor <;> constructor <;> intro e
    · apply (lt_div_iff₀ den).mpr; nlinarith only [e]
    · have := (lt_div_iff₀ den).mp e; nlinarith only [this]
    · apply mul_right_cancel₀ den.ne'; nlinarith only [e,cal]
    · subst m; nlinarith only [cal]
  have char (j : ℕ) m : fit j m ↔ m∈Ioo d U ∧ (X m)^(j+2)<Y m := by
    constructor
    · rintro ⟨⟨mp,mu⟩,v,⟨vp,vu⟩,r,⟨rp,ru⟩,bh,dh⟩
      have a : X m=v*r := (div_eq_iff (sub_ne_zero.mpr mu.ne')).mpr (by linarith only [bh])
      have e : Y m=v*r^(j+2) := (div_eq_iff mp.ne').mpr (by linarith only [dh])
      have powr : r^(j+2)<r := by
        rw [show j+2=(j+1)+1 by omega,pow_succ]; nlinarith only
          [mul_pos rp (sub_pos.mpr (pow_lt_one₀ rp.le ru (by omega : j+1≠0)))]
      have powv : v^(j+2)<v := by
        rw [show j+2=(j+1)+1 by omega,pow_succ]; nlinarith only
          [mul_pos vp (sub_pos.mpr (pow_lt_one₀ vp.le vu (by omega : j+1≠0)))]
      have ym : 0<Y m := e ▸ mul_pos vp (pow_pos rp _)
      have yx : Y m<X m := by rw [a,e]; exact mul_lt_mul_of_pos_left powr vp
      refine ⟨⟨?_,(cmp _ mp mu).1.mp yx⟩,?_⟩
      · have mul := mul_pos ym mp; rw [show Y m*m=m-d from div_mul_cancel₀ _ mp.ne'] at mul
        exact sub_pos.mp mul
      · rw [a,e,mul_pow]; exact mul_lt_mul_of_pos_right powv (pow_pos rp _)
    · rintro ⟨mi,pow⟩; have mp := dp.trans mi.1; have mu := mi.2.trans (Ub.trans bu)
      have bx := xb m ⟨mi.1.le,mi.2.le⟩; have yx := (cmp _ mp mu).1.mpr mi.2
      let ratio := Y m/X m; have xu : X m^(j+1)<ratio :=
        (lt_div_iff₀ bx.1).mpr (by simpa only [pow_succ] using pow)
      have qu : ratio<1 := (div_lt_one bx.1).mpr yx
      obtain ⟨r,ri,atR⟩ := intermediate_value_Icc bx.2.le
        (show ContinuousOn (fun r : ℝ => r^(j+1)) (Icc (X m) 1) by fun_prop)
        (show ratio∈Icc ((X m)^(j+1)) ((1:ℝ)^(j+1)) by simpa only [one_pow] using ⟨xu.le,qu.le⟩)
      have xr : X m<r := ri.1.lt_of_ne (fun h => by rw [←h] at atR; exact xu.ne atR)
      have ru : r<1 := ri.2.lt_of_ne (fun h => by
        rw [h] at atR; dsimp at atR; rw [one_pow] at atR; linarith)
      have rp := bx.1.trans xr; refine ⟨⟨mp,mu⟩,X m/r,⟨div_pos bx.1 rp,(div_lt_one rp).mpr xr⟩,
        r,⟨rp,ru⟩,?_,?_⟩
      · have h : X m*(1-m)=b-m := div_mul_cancel₀ _ (sub_ne_zero.mpr mu.ne')
        calc
          b = m+X m*(1-m) := by linarith only [h]
          _ = _ := by field_simp [rp.ne']
      · change r^(j+1)=Y m/X m at atR; have h := (eq_div_iff bx.1.ne').mp atR
        have ym : Y m*m=m-d := div_mul_cancel₀ _ mp.ne'
        rw [show j+2=(j+1)+1 by omega,pow_succ]
        calc
          d = m-Y m*m := by linarith only [ym]
          _ = m-(r^(j+1)*X m)*m := by rw [h]
          _ = _ := by field_simp [rp.ne']
  let Z := fun m : ℝ => Y m-X m^(n+2)
  have inc : StrictMonoOn Z (Icc d U) := by
    intro x hx y hy xy; have xp := dp.trans_le hx.1; have yp := dp.trans_le hy.1
    have ux := hx.2.trans_lt (Ub.trans bu); have uy := hy.2.trans_lt (Ub.trans bu)
    have l : X y<X x := (div_lt_div_iff₀ (sub_pos.mpr uy) (sub_pos.mpr ux)).mpr
      (by nlinarith only [mul_pos (sub_pos.mpr xy) (sub_pos.mpr bu)])
    have g : Y x<Y y := (div_lt_div_iff₀ xp yp).mpr (by
      nlinarith only [mul_pos dp (sub_pos.mpr xy)])
    dsimp only [Z]; linarith only [g,pow_le_pow_left₀ (xb y hy).1.le l.le (n+2)]
  have ct : ContinuousOn Z (Icc d U) := by
    apply ContinuousOn.sub _ (ContinuousOn.pow _ _)
    · exact (continuousOn_id.sub continuousOn_const).div continuousOn_id (fun x h =>
        (dp.trans_le h.1).ne')
    · exact (continuousOn_const.sub continuousOn_id).div (continuousOn_const.sub continuousOn_id)
        (fun x h => sub_ne_zero.mpr (h.2.trans_lt (Ub.trans bu)).ne')
  have start : Z d<0 := by
    dsimp only [Z,Y]; rw [sub_self,zero_div]; linarith only [pow_pos (xb d ⟨le_rfl,dU.le⟩).1 (n+2)]
  have stop : 0<Z U := by
    have x:=xb U ⟨dU.le,le_rfl⟩; have eq: Y U=X U := (cmp U (dp.trans dU) (Ub.trans bu)).2.mpr rfl
    dsimp only [Z]
    rw [eq,pow_succ]
    have small := pow_lt_one₀ x.1.le x.2 (by omega : n+1≠0)
    nlinarith only [mul_pos x.1 (sub_pos.mpr small)]
  obtain ⟨L,LI,hit⟩ := intermediate_value_Icc dU.le ct (show 0∈Icc (Z d) (Z U) from
    ⟨start.le,stop.le⟩)
  have dL := LI.1.lt_of_ne (fun h => by rw [←h] at hit; linarith)
  have LU := LI.2.lt_of_ne (fun h => by rw [h] at hit; linarith)
  refine ⟨L,⟨dL,LU⟩,?_,?_⟩
  · intro m; rw [char]; constructor
    · rintro ⟨h,x⟩; refine ⟨(inc.lt_iff_lt LI ⟨h.1.le,h.2.le⟩).mp ?_,h.2⟩
      rw [hit]; exact sub_pos.mpr x
    · intro h; have z := inc LI (show m∈Icc d U from ⟨dL.le.trans h.1.le,h.2.le⟩) h.1
      rw [hit] at z; exact ⟨⟨dL.trans h.1,h.2⟩,sub_pos.mp z⟩
  · apply (char ..).mpr; refine ⟨⟨dL,LU⟩,?_⟩; have x := xb L LI
    have eq : Y L=X L^(n+2) := sub_eq_zero.mp hit; rw [eq,show n+1+2=n+2+1 by omega,pow_succ]
    simpa only [mul_one] using (mul_lt_mul_of_pos_left x.2 (pow_pos x.1 (n+2)))

end InformationTheory
