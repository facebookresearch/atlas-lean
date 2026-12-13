/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-! # The unknown circumference of a two-directional tape scan -/

@[expose] public section
namespace RingSurvey
open Finset

private def N (n : ℕ) : ℝ := n+1
private theorem npos (n : ℕ) : 0<N n := by dsimp [N]; positivity
private def rank {n : ℕ} (i : Fin (n + 1)) : ℝ := i.val
private def steps {n : ℕ} (i j : Fin (n + 1)) : ℝ := rank j-rank i+if j < i then N n else 0

private theorem ranks (n : ℕ) : 2*(∑ i : Fin (n + 1),rank i)=(n:ℝ)*N n := by
  have h:=Finset.sum_range_id_mul_two (n+1); rw [Nat.add_sub_cancel] at h
  have g : 2*(∑ i : Fin (n+1),i.val)=n*(n+1) := by
    rw [Fin.sum_univ_eq_sum_range (fun x => x)]; nlinarith only [h]
  have eq:=congrArg (fun k : ℕ => (k:ℝ)) g
  simpa [rank,N] using eq

private theorem wrap {n : ℕ} (i : Fin (n + 1)) :
    (∑ j : Fin (n + 1),if j < i then N n else 0)=rank i*N n := by
  rw [sum_ite]; simp [rank,show univ.filter (fun j : Fin (n + 1) => j < i)=Iio i by ext; simp,
    Fin.card_Iio,nsmul_eq_mul]

private theorem rowSum {n : ℕ} (i : Fin (n + 1)) : (∑ j,steps i j)=(n:ℝ)*N n/2 := by
  simp only [steps,sum_add_distrib,sum_sub_distrib,wrap,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one]; change _-N n*rank i+rank i*N n=_
  linarith only [ranks n]

private theorem mirror {n : ℕ} (i j : Fin (n + 1)) :
    steps i j+steps j i=if j=i then 0 else N n := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [steps,h,h.not_gt,h.ne.symm]; ring
  · simp [steps]
  · simp [steps,h,h.not_gt,h.ne]; ring

private theorem colSum {n : ℕ} (i : Fin (n + 1)) : (∑ j,steps j i)=(n:ℝ)*N n/2 := by
  have z:=sum_congr (s₁:=univ) rfl (fun j _ => mirror i j); rw [sum_add_distrib,rowSum] at z
  have s : (∑ j : Fin (n + 1),if j=i then 0 else N n)=(n:ℝ)*N n := by
    simp [sum_ite,show univ.filter (fun j : Fin (n + 1) => ¬j=i)=univ.erase i by
      ext; simp,nsmul_eq_mul]
  rw [s] at z; linarith

/-- **A directional seek averages actual distances to the target through one startup fee.**
There are $n+1$ sites numbered around the ring from zero. The circumference
is $(n+1)t$ and site $i$ has clockwise position $it+v_i$. Its target mass
is $(t+u_i)/((n+1)t)$, with $u$ of total zero. Positive gaps and masses
give the physical model. The startup fee is $h-nt/2$. In the clockwise
mode the scan moves forward until first reaching the target; the other mode
takes the opposite arc, and both travel zero to their starting site.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies addressed tape visits. The circular timing register is local. Defined here. -/
noncomputable def reading {n : ℕ} (t h : ℝ) (u v : Fin (n + 1) → ℝ) (clockwise : Bool)
    (i : Fin (n + 1)) : ℝ := h-n*t/2+∑ j, ((t+u j)/(((n:ℝ)+1)*t))*
      (if clockwise then t*((j.val:ℝ)-i.val+if j < i then (n:ℝ)+1 else 0)+v j-v i
       else t*((i.val:ℝ)-j.val+if i < j then (n:ℝ)+1 else 0)+v i-v j)

private def cross {n : ℕ} (u v : Fin (n + 1) → ℝ) := ∑ j,u j*v j
private noncomputable def forwardBias {n : ℕ} (u v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :=
  ((∑ j,u j*steps i j)+(∑ j,v j))/N n-v i

private theorem normal {n : ℕ} (t h : ℝ) (u v : Fin (n + 1) → ℝ) (pos : 0 < t)
    (zero : ∑ j, u j = 0) (i : Fin (n + 1)) :
    reading t h u v true i=h+forwardBias u v i+cross u v/(N n*t) := by
  have nn:=npos n
  have split (j) : (t+u j)*(t*steps i j+v j-v i)=t^2*steps i j+t*(u j*steps i j)+
      t*v j-t*v i+u j*v j-v i*u j := by ring
  change h-n*t/2+(∑ j,((t+u j)/(N n*t))*(t*steps i j+v j-v i))=_
  simp_rw [div_mul_eq_mul_div,←sum_div,split,sum_sub_distrib,sum_add_distrib,←mul_sum]
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum]
  rw [rowSum,zero]; simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one]; dsimp [forwardBias,cross,N] at *; field_simp; ring

private theorem plus {n : ℕ} (t h : ℝ) (u v : Fin (n + 1) → ℝ) (pos : 0 < t)
    (zero : ∑ j, u j = 0) (i : Fin (n + 1)) :
    reading t h u v true i+reading t h u v false i=2*h-u i := by
  let w:=fun j => (t+u j)/(N n*t)
  have mass : ∑ j,w j=1 := by
    simp [w,←sum_div,sum_add_distrib,zero,N,nsmul_eq_mul, pos.ne',show (n:ℝ)+1≠0 by positivity]
  have arc j : t*steps i j+v j-v i+(t*steps j i+v i-v j)=if i=j then 0 else N n*t := by
    have k:=mirror i j; by_cases e : i=j <;> simp [e,eq_comm] at k ⊢ <;>
      nlinarith only [congrArg (t*·) k]
  change (h-n*t/2+(∑ j,w j*(t*steps i j+v j-v i)))+
    (h-n*t/2+(∑ j,w j*(t*steps j i+v i-v j)))=_
  have add := sum_congr (s₁:=univ) rfl (fun j _ => congrArg (w j*·) (arc j))
  simp only [mul_add,sum_add_distrib] at add
  have excl (j) : w j*(if i=j then 0 else N n*t)=w j*(N n*t)-(if i=j then w j*(N n*t) else 0) := by
    by_cases e : i=j <;> simp [e]
  simp_rw [excl,sum_sub_distrib,←sum_mul,sum_ite_eq,mem_univ,ite_true,mass,one_mul] at add
  have w0 : w i*(N n*t)=t+u i := div_mul_cancel₀ _ (mul_pos (npos _) pos).ne'
  rw [w0] at add; dsimp [N] at add; linarith

/-- **The total directional imbalance measures weighted position offsets.**
On $n+1$ named sites take $t>0$ and a target excess list $u$ of total zero.
Write $v$ for the offsets from equally spaced sites. Sum the clockwise minus
counterclockwise reading over all starts. The result is twice the sum of
$u_i v_i$, divided by $t$, independently of the common fee. No positivity
of individual gaps or masses is needed for this identity.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies address positions. The two-way imbalance is local. Proved here. -/
theorem imbalance {n : ℕ} (t h : ℝ) (u v : Fin (n + 1) → ℝ) (pos : 0 < t) (zero : ∑ j, u j = 0) :
    (∑ i,(reading t h u v true i-reading t h u v false i))=2*(∑ i,u i*v i)/t := by
  have nn:=npos n
  have center : ∑ i,forwardBias u v i=0 := by
    simp only [forwardBias,sum_sub_distrib,←sum_div,sum_add_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    rw [sum_comm]; simp_rw [←mul_sum,colSum,←sum_mul,zero,zero_mul,zero_add]
    dsimp [N]; field_simp; ring
  have e i : reading t h u v true i-reading t h u v false i=
      2*forwardBias u v i+2*(cross u v/(N n*t))+u i := by
    linarith only [plus t h u v pos zero i,normal t h u v pos zero i]
  simp_rw [e,sum_add_distrib,←mul_sum,center,zero]; simp [cross,N,nsmul_eq_mul]; field_simp

/-- **Two directional surveys agree exactly along one possible change of circumference.**
Both models have $n+1$ sites, positive mean gaps and target excesses summing
to zero. In each the first named site is at position zero. Equality of both
mean seek readings at every start is equivalent to equality of the centered
fees, target excesses and position offsets, together with either equal mean
gaps or a zero sum of the products of the common excesses and offsets. In
particular a nonzero measured directional imbalance identifies the whole
model, whereas in the balanced case every physically allowed mean gap fits.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies addressed positions. The joint calibration fiber is local. Proved here. -/
theorem fiber {n : ℕ} (t T h H : ℝ) (u v U V : Fin (n + 1) → ℝ) (pt : 0 < t) (pT : 0 < T)
    (zu : ∑ i, u i = 0) (zU : ∑ i, U i = 0) (vo : v 0 = 0) (Vo : V 0 = 0) :
    (∀ i,reading t h u v true i=reading T H U V true i ∧
      reading t h u v false i=reading T H U V false i) ↔
    h=H ∧ u=U ∧ v=V ∧ (t=T ∨ (∑ i,u i*v i)=0) := by
  constructor
  · intro obs; have pair i : 2*h-u i=2*H-U i := by
      rw [←plus t h u v pt zu,←plus T H U V pT zU,(obs i).1,(obs i).2]
    have z:=sum_congr (s₁:=univ) rfl (fun i _ => pair i)
    have dz : h=H ∨ (n:ℝ)+1=0 := by simpa [sum_sub_distrib,zu,zU,nsmul_eq_mul] using z
    have hh : h=H := dz.resolve_right (by positivity)
    subst H; have uu : u=U := funext (fun i => by linarith only [pair i]); subst U
    have imb:=sum_congr (s₁:=univ) rfl (fun i _ => congrArg₂ (· - ·) (obs i).1 (obs i).2)
    rw [imbalance t h u v pt zu,imbalance T h u V pT zu] at imb
    have shared : cross u v/(N n*t)=cross u V/(N n*T) := by
      dsimp [cross]; field_simp [pt.ne',pT.ne',(npos n).ne'] at imb ⊢; linarith
    have atSite i := (obs i).1
    simp only [normal t h u v pt zu,normal T h u V pT zu,shared,
      add_left_inj,add_right_inj] at atSite
    have atZero:=atSite 0; dsimp [forwardBias] at atZero
    have vv : v=V := by
      funext i; have eq:=atSite i; dsimp [forwardBias] at eq; rw [vo,Vo] at atZero
      rw [add_div,add_div] at eq atZero; linarith only [eq,atZero]
    subst V; refine ⟨rfl,rfl,rfl,?_⟩
    by_cases same : t=T; · exact Or.inl same
    right; field_simp [pt.ne',pT.ne'] at imb
    have z' : (∑ i,u i*v i)*(T-t)=0 := by linarith only [imb]
    exact (mul_eq_zero.mp z').resolve_right (sub_ne_zero.mpr (Ne.symm same))
  · rintro ⟨rfl,rfl,rfl,key⟩ i; rcases key with rfl|key
    · exact ⟨rfl,rfl⟩
    · have fw : reading t h u v true i=reading T h u v true i := by
        simp [normal,pt,pT,zu,cross,key]
      exact ⟨fw,by linarith only [plus t h u v pt zu i,plus T h u v pT zu i,fw]⟩

/-- **The physical mean gaps satisfy a sharp lower cutoff and the balance condition.**
On $n+1$ cyclically ordered sites the reference mean gap $t$ is positive,
the target excesses sum to zero and the first position offset is zero.
The startup fee can be any real number. For a proposed positive mean gap
$T$, a physical fit has strictly positive neighboring gaps (including the
wraparound gap), positive target masses summing to one, and both reference
readings at every start. A physical fit exists exactly when $T$ is
strictly larger than every negative target excess and every drop of the
position offset across a forward edge; and either $T=t$ or the excesses
and offsets have zero dot product. When the dot product vanishes there is
no upper bound on circumference. Its value is $(n+1)T$.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies addressed tape positions. The attained circumference set is local. Proved here. -/
theorem physical {n : ℕ} (t T h : ℝ) (u v : Fin (n + 1) → ℝ) (pt : 0 < t) (pT : 0 < T)
    (zu : ∑ i, u i = 0) (v0 : v 0 = 0) :
    (∃ H : ℝ,∃ U V : Fin (n+1) → ℝ,(∑ i,U i)=0 ∧ V 0=0 ∧
      (∀ i,0 < (T+U i)/(((n:ℝ)+1)*T) ∧ 0 < T+V (i+1)-V i) ∧
      (∑ i,(T+U i)/(((n:ℝ)+1)*T))=1 ∧ (∑ i,(T+V (i+1)-V i))=((n:ℝ)+1)*T ∧
      ∀ i,reading t h u v true i=reading T H U V true i ∧
        reading t h u v false i=reading T H U V false i) ↔
    (∀ i,-u i<T ∧ v i-v (i+1)<T) ∧ (t=T ∨ (∑ i,u i*v i)=0) := by
  have den : 0<((n:ℝ)+1)*T := by positivity
  constructor
  · rintro ⟨H,U,V,z,vz,positive,_,_,obs⟩
    obtain ⟨rfl,rfl,rfl,hc⟩:=(fiber _ _ _ _ _ _ _ _ pt pT zu z v0 vz).mp obs
    refine ⟨fun i => ?_,hc⟩; obtain ⟨a,b⟩:=positive i
    have k:=(div_pos_iff_of_pos_right den).mp a; exact ⟨by linarith,by linarith⟩
  · rintro ⟨lower,hc⟩; refine ⟨h,u,v,zu,v0,fun i => ?_,?_,?_,?_⟩
    · obtain ⟨a,b⟩:=lower i; exact ⟨div_pos (by linarith) den,by linarith⟩
    · rw [←sum_div,sum_add_distrib,zu]; simp [nsmul_eq_mul,den.ne']
    · have rot : ∑ i,v (i+1)=∑ i,v i := Equiv.sum_comp (Equiv.addRight (1 : Fin (n+1))) v
      rw [sum_sub_distrib,sum_add_distrib,rot]; simp [nsmul_eq_mul]
    · exact (fiber t T h h u v u v pt pT zu zu v0 v0).mpr ⟨rfl,rfl,rfl,hc⟩

end RingSurvey
