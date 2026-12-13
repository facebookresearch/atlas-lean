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

/-- **An informative regime flag need not shorten a majority inspection.**
Three votes are independent conditional on their regime. Their respective positive chances
are $1-a,b,a$ in the first regime and $a,b,1-a$ in the other, where $0<a<1/2$ and
$1-2a(1-a)<b<1-a$. Inspect distinct votes until a majority is known, choosing the next vote
after seeing each answer. A preliminary flag, independent of the votes given the regime, names
the correct regime with probability $z$ in either regime. Put $C=a(b-a)$ and
$D=(1-a)(1-b-a)$. For prior probability $w$ of the first regime with $1/2<w<1$ and
$Dw<C(1-w)$, the flag gives no improvement exactly when its accuracy $1/2\le z\le1$ is at
most $H(w)=\min(w,C(1-w)/(Dw+C(1-w)))$. Improvement means increasing the best probability
of stopping after two inspections. The largest such no-improvement threshold over these priors
is attained uniquely at $w=\sqrt C/(\sqrt C+\sqrt D)$ and equals that prior.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.24, p. 179, uses conditionally independent binary observations.
Proved here: the sharp flag-accuracy threshold and the extremal prior for adaptive inspection.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem regime_flag_inspection_plateau (a b : ℝ) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hb : 1 - 2 * a * (1 - a) < b ∧ b < 1 - a) :
    let C:=a*(b-a); let D:=(1-a)*(1-b-a)
    let H:=fun w : ℝ=>min w (C*(1-w)/(D*w+C*(1-w)))
    let t:=Real.sqrt C/(Real.sqrt C+Real.sqrt D)
    let best:=fun u v : ℝ=>let p:=(1-a)*u+a*v; let q:=a*u+(1-a)*v
      let A:=a*(1-a)*(u+v)
      max (max (b*p) A+max ((1-b)*q) A)
        (max (max (b*q) A+max ((1-b)*p) A) (max p q))
    t ∈ Ioo (1/2:ℝ) 1 ∧ D*t<C*(1-t) ∧ ∀ w∈Ioo (1/2:ℝ) 1,D*w<C*(1-w) →
      H w≤t ∧ (H w=t ↔ w=t) ∧ ∀ z∈Icc (1/2:ℝ) 1,
        let guided:=best (w*z) ((1-w)*(1-z))+best (w*(1-z)) ((1-w)*z)
        best w (1-w)≤guided ∧ (guided=best w (1-w) ↔ z≤H w) := by
  intro C D H t best; obtain ⟨ap,au⟩:=ha; obtain ⟨bl,bu⟩:=hb
  have half : (1/2:ℝ)<b := by nlinarith only [bl,sq_nonneg (a-1/2)]
  have bp : 0<b := by linarith
  have dp : 0<D := mul_pos (by linarith) (by linarith)
  have cd : D<C := by dsimp only [D,C]; nlinarith only [bl]
  have cp:=dp.trans cd
  let F:=fun u v : ℝ=>b*((1-a)*u+a*v)+a*(1-a)*(u+v)
  have cell (u v : ℝ) (pu : 0≤u) (pv : 0≤v) : F u v≤best u v ∧
      (best u v=F u v ↔ v≤u ∧ D*u≤C*v) := by
    let p:=(1-a)*u+a*v; let q:=a*u+(1-a)*v; let A:=a*(1-a)*(u+v)
    let S:=fun x y : ℝ=>max (b*x) A+max ((1-b)*y) A
    change b*p+A≤max (S p q) (max (S q p) (max p q)) ∧ _
    have left x y : b*x+A≤S x y := add_le_add (le_max_left ..) (le_max_right ..)
    have ge:=le_trans (left p q) (le_max_left (S p q) (max (S q p) (max p q)))
    refine ⟨ge,?_⟩; change max (S p q) (max (S q p) (max p q))=b*p+A ↔ _
    have cut : (1-b)*p-A=D*u-C*v := by dsimp [p,A,C,D]; ring
    have ord : p-q=(1-2*a)*(u-v) := by dsimp [p,q]; ring
    constructor
    · intro e; have cube:=max_le_iff.mp e.le; have r:=max_le_iff.mp cube.2
      have o : b*q+A≤b*p+A := (left q p).trans r.1
      have h : q≤p := by by_contra! bad; nlinarith only [o,mul_pos bp (sub_pos.mpr bad)]
      refine ⟨?_,?_⟩
      · by_contra! bad; nlinarith only [h,ord,mul_neg_of_pos_of_neg
          (show 0<1-2*a by linarith) (sub_neg.mpr bad)]
      · linarith only [(max_le_iff.mp r.2).1,cut]
    · rintro ⟨vu,cl⟩; have qp : q≤p := by
        nlinarith only [ord,mul_nonneg (show 0≤1-2*a by linarith) (sub_nonneg.mpr vu)]
      have pl : (u+v)/2≤p := by dsimp only [p,q] at *; linarith
      have cap : A≤b*p := by
        have h1:=mul_nonneg (sq_nonneg (a-1/2)) (add_nonneg pu pv)
        have h2:=mul_nonneg (sub_nonneg.mpr half.le) (show 0≤p by linarith)
        dsimp only [A]; nlinarith only [pl,h1,h2]
      have rp : (1-b)*p≤A := by linarith only [cl,cut]
      have rq : (1-b)*q≤A := (mul_le_mul_of_nonneg_left qp (by linarith)).trans rp
      apply le_antisymm _ ge; apply max_le
      · dsimp only [S]; rw [max_eq_left cap,max_eq_right rq]
      · apply max_le
        · dsimp only [S]; rw [max_eq_right rp]; exact add_le_add
            (max_le (mul_le_mul_of_nonneg_left qp bp.le) cap) (le_refl A)
        · rw [max_eq_left qp]; linarith only [rp]
  let c:=Real.sqrt C; let d:=Real.sqrt D
  have dpos : 0<d := Real.sqrt_pos.mpr dp
  have cpos : 0<c := Real.sqrt_pos.mpr cp
  have sqc : c^2=C := Real.sq_sqrt cp.le; have sqd : d^2=D := Real.sq_sqrt dp.le
  have dc : d<c := by
    by_contra! h
    nlinarith only [sqc,sqd,cd,mul_nonneg (sub_nonneg.mpr h) (add_nonneg cpos.le dpos.le)]
  have et : t*(c+d)=c := div_mul_cancel₀ _ (add_pos cpos dpos).ne'
  have ht : 1/2<t := (lt_div_iff₀ (add_pos cpos dpos)).mpr (by linarith)
  have tu : t<1 := (div_lt_one (add_pos cpos dpos)).mpr (by linarith)
  have balance : C*(1-t)^2=D*t^2 := by
    rw [←sqc,←sqd]; have e : c*(1-t)=d*t := by linarith only [et]
    nlinarith only [congrArg (·^2) e]
  have inner : D*t<C*(1-t) := by
    apply (mul_lt_mul_iff_left₀ (add_pos cpos dpos)).mp
    nlinarith only [congrArg (D*·) et,congrArg (C*·) et,
      mul_pos (mul_pos cpos dpos) (sub_pos.mpr dc),congrArg (·*c) sqd,congrArg (·*d) sqc]
  refine ⟨⟨ht,tu⟩,inner,?_⟩; intro w hw order
  have wp : 0<w := by linarith [hw.1]
  have wu:=sub_pos.mpr hw.2
  let den:=D*w+C*(1-w); have pos : 0<den := add_pos (mul_pos dp wp) (mul_pos cp wu)
  have plane : C*(1-w)-t*den=(t-w)*(D*t+C*(1-t)) := by
    dsimp only [den]; linear_combination balance
  have strength : 0<D*t+C*(1-t) := by positivity
  have extremes : H w≤t ∧ (H w=t ↔ w=t) := by
    change min w (C*(1-w)/den)≤t ∧ _
    rcases lt_trichotomy w t with l|e|l
    · have less : H w<t := (min_le_left ..).trans_lt l
      exact ⟨less.le,iff_of_false less.ne l.ne⟩
    · have val : C*(1-w)/den=t := (div_eq_iff pos.ne').mpr (by
        have zero : t-w=0 := by linarith only [e]
        rw [zero,zero_mul] at plane; linarith only [plane])
      have win : H w=t := by change min w (C*(1-w)/den)=t; rw [val,e,min_self]
      exact ⟨win.le,iff_of_true win e⟩
    · have less : C*(1-w)/den<t := (div_lt_iff₀ pos).mpr (by
        nlinarith only [plane,mul_neg_of_neg_of_pos (sub_neg.mpr l) strength])
      have strict : H w<t := (min_le_right ..).trans_lt less
      exact ⟨strict.le,iff_of_false strict.ne l.ne'⟩
  refine ⟨extremes.1,extremes.2,?_⟩; intro z hz guided
  have zp : 0≤z := by linarith [hz.1]
  have zu:=sub_nonneg.mpr hz.2
  have p:=cell (w*z) ((1-w)*(1-z)) (mul_nonneg wp.le zp) (mul_nonneg wu.le zu)
  have q:=cell (w*(1-z)) ((1-w)*z) (mul_nonneg wp.le zu) (mul_nonneg wu.le zp)
  have base:=(cell w (1-w) wp.le wu.le).2.mpr ⟨by linarith [hw.1],order.le⟩
  have addF : F (w*z) ((1-w)*(1-z))+F (w*(1-z)) ((1-w)*z)=F w (1-w) := by dsimp [F]; ring
  dsimp only [guided]; rw [base]; refine ⟨by linarith only [addF,p.1,q.1],?_⟩
  constructor
  · intro e
    have a:=p.2.mp (by linarith only [addF,p.1,q.1,e])
    have b:=q.2.mp (by linarith only [addF,p.1,q.1,e])
    apply le_min (by nlinarith only [b.1]); apply (le_div_iff₀ pos).mpr
    dsimp only [den]; nlinarith only [a.2]
  · intro e; have lim:=le_min_iff.mp e; have h:=(le_div_iff₀ pos).mp lim.2
    have zhi : 1-z≤z := by linarith [hz.1]
    have lr : (1-w)*z≤w*(1-z) := by nlinarith only [lim.1]
    have rate : D*(w*z)≤C*((1-w)*(1-z)) := by dsimp only [den] at h; nlinarith only [h]
    have l':=(mul_le_mul_of_nonneg_left zhi wu.le).trans
      (lr.trans (mul_le_mul_of_nonneg_left zhi wp.le))
    have r':=(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left zhi wp.le) dp.le).trans
      (rate.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left zhi wu.le) cp.le))
    rw [p.2.mpr ⟨l',rate⟩,q.2.mpr ⟨lr,r'⟩,addF]

end InformationTheory
