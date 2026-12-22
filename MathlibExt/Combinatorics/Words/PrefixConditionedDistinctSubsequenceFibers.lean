/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

/-! # Binary continuations of a given distinct-subsequence total -/

@[expose] public section
namespace SubwordCone

/-- **Shift the two first-letter buckets by one when prepending a bit.**
The reading includes the empty subsequence once: it is the sum of the two shifted
buckets minus one. Distinct strings, not positional embeddings, are counted.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
finite words. The binary coordinates use the distinct-subsequence head-bucket update. Defined
here. -/
def buckets : List Bool → Nat × Nat
  | [] => (1,1)
  | b::w => let (x,y) := buckets w; if b then (x,x+y) else (x+y,y)

/-- **The two columns of a prefix act on the continuation's shifted bucket pair.**
The four entries are stored in row order.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
ordered prefixes. The nonnegative prefix transform is local. Defined here. -/
def rows : List Bool → Nat × Nat × Nat × Nat
  | [] => (1,0,0,1)
  | b::w => let (a,c,d,e) := rows w; if b then (a,c,a+d,c+e) else (a+d,c+e,d,e)

/-- **A prefix restricts the primitive numerators that fit a distinct-subsequence total.**
Fix the prefix and write its matrix in row order as $a,b,c,d$. Test a proposed
shifted first bucket $X$ and second bucket $Y$ (their sum is one plus the requested
total). There is exactly one continuation with these readings if $X,Y$ are
coprime and $dX>bY$ and $aY>cX$; otherwise none. Endpoints of the interval of
numerators at a fixed sum are excluded. The empty prefix and empty continuation
are allowed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies words only. Historical credit for the rational tree: N. Calkin and H. Wilf,
"Recounting the Rationals" (2000) (not read; unverified). The prefix-conditioned fiber is
local. Proved here. -/
theorem continuations (p : List Bool) (X Y : Nat) :
    let (a,b,c,d) := rows p
    let ok := X.Coprime Y ∧ b*Y<d*X ∧ c*X<a*Y
    ((∃ v,buckets (p++v)=(X,Y)) ↔ ok) ∧
      ∀ v w,buckets (p++v)=(X,Y) → buckets (p++w)=(X,Y) → v=w := by
  have valid w : 0<(buckets w).1 ∧ 0<(buckets w).2 ∧ (buckets w).1.Coprime (buckets w).2 := by
    induction w with
    | nil => decide
    | cons b w ih =>
      generalize h : buckets w=z at ih; obtain ⟨x,y⟩ := z
      change 0<x ∧ 0<y ∧ x.Coprime y at ih; cases b
      · simp only [buckets,h,Bool.false_eq_true,ite_false]
        exact ⟨by omega,ih.2.1,Nat.coprime_add_self_left.2 ih.2.2⟩
      · simp only [buckets,h,ite_true]
        exact ⟨ih.1,by omega,by
          rw [Nat.add_comm]; exact Nat.coprime_add_self_right.2 ih.2.2⟩
  have onto u v (up : 0<u) (vp : 0<v) (cp : Nat.Coprime u v) : ∃ w,buckets w=(u,v) := by
    generalize he : u+v=n; induction n using Nat.strong_induction_on generalizing u v with
    | ind n ih =>
      rcases lt_trichotomy u v with lt|rfl|gt
      · obtain ⟨w,hw⟩ := ih (u+(v-u)) (by omega) u (v-u) up (by omega)
          ((Nat.coprime_sub_self_right lt.le).2 cp) rfl
        exact ⟨true::w,by simp [buckets,hw]; omega⟩
      · have eq : u=1 := by simpa [Nat.Coprime] using cp
        subst u; exact ⟨[],rfl⟩
      · obtain ⟨w,hw⟩ := ih ((u-v)+v) (by omega) (u-v) v (by omega) vp
          ((Nat.coprime_sub_self_left gt.le).2 cp) rfl
        exact ⟨false::w,by simp [buckets,hw]; omega⟩
  have inj : Function.Injective buckets := by
    intro v; induction v with
    | nil => intro w h; cases w with
             | nil => rfl
             | cons b w => have pos := valid w; generalize hw : buckets w=z at *; obtain ⟨x,y⟩ := z
                           cases b <;> simp [buckets,hw] at h <;> omega
    | cons b v ih =>
      intro w h; have vp := valid v; generalize hv : buckets v=z at vp; obtain ⟨x,y⟩ := z
      cases w with
      | nil => cases b <;> simp [buckets,hv] at h <;> omega
      | cons d w =>
        have wp := valid w; generalize hw : buckets w=z at wp; obtain ⟨k,l⟩ := z
        cases b <;> cases d <;> simp [buckets,hv,hw] at h <;>
          first | omega | congr 1; apply ih; rw [hv,hw]; congr 1 <;> omega
  have mat u v : let (a,b,c,d):=rows u; let (x,y):=buckets v
      buckets (u++v)=(a*x+b*y,c*x+d*y) ∧ a*d=c*b+1 := by
    induction u with
    | nil => simp [rows]
    | cons t u ih =>
      generalize r : rows u=z at *; obtain ⟨a,b,c,d⟩ := z
      generalize k : buckets v=z at *; obtain ⟨x,y⟩ := z
      obtain ⟨h,det⟩ := ih; cases t <;>
        simp only [rows,r,List.cons_append,buckets,h,Bool.false_eq_true,ite_false,ite_true,
          Prod.mk.injEq,true_and,and_true] <;> constructor <;> nlinarith
  generalize R : rows p=z; obtain ⟨a,b,c,d⟩ := z; dsimp
  refine ⟨⟨?_,?_⟩,fun v w hv hw => List.append_cancel_left (inj (hv.trans hw.symm))⟩
  · rintro ⟨v,h⟩; have m := mat p v; rw [R] at m; have pos := valid v
    generalize eq : buckets v=z at *; obtain ⟨i,j⟩ := z; obtain ⟨k,det⟩ := m
    have cp := (valid (p++v)).2.2; rw [h] at cp; rw [h] at k
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj k; refine ⟨cp,?_,?_⟩ <;>
      nlinarith [congrArg (·*i) det,congrArg (·*j) det]
  · rintro ⟨cp,lo,hi⟩; let i := d*X-b*Y; let j := a*Y-c*X
    have di : i+b*Y=d*X := Nat.sub_add_cancel lo.le; have dj : j+c*X=a*Y := Nat.sub_add_cancel hi.le
    have det := (mat p []).2; rw [R] at det
    have hx : a*i+b*j=X := by nlinarith [congrArg (a*·) di,congrArg (b*·) dj,congrArg (·*X) det]
    have hy : c*i+d*j=Y := by nlinarith [congrArg (c*·) di,congrArg (d*·) dj,congrArg (·*Y) det]
    have cop : i.Coprime j := by
      change i.gcd j=1; apply Nat.dvd_one.mp; rw [←cp.gcd_eq_one]; apply Nat.dvd_gcd <;> first
        | rw [←hx]; exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) _)
            (dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _)
        | rw [←hy]; exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) _)
            (dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _)
    obtain ⟨w,hw⟩ := onto i j (Nat.sub_pos_of_lt lo) (Nat.sub_pos_of_lt hi) cop
    have h := mat p w; rw [R,hw] at h; exact ⟨w,h.1.trans (Prod.ext hx hy)⟩

end SubwordCone
