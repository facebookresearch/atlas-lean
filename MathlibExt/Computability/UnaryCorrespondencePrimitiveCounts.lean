/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! # Two unary correspondence dominoes with opposite length differences -/

@[expose] public section
namespace UnaryDomino

/-- **Read a binary tile-index word as a pair of unary concatenations.**
For the false tile the upper word is $a$ symbols longer than its lower word; for the true
tile the lower word is $b$ symbols longer. The base lengths $u,v$ are unrelated.

Source: J. Erickson, Models of Computation, Fall 2014 lecture, compilation updated 28 December
2018, Lecture 8, §8.5, Post correspondence problem, p. 5,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the unary
two-pair specialization of word correspondence. -/
def render (a b u v : Nat) (s : List Bool) : List Unit × List Unit :=
  (s.flatMap (fun k => List.replicate (if k then v else u+a) ()),
   s.flatMap (fun k => List.replicate (if k then v+b else u) ()))

/-- **Enumerate index sequences with a fixed number of tiles of each kind.**
Different orders are different certificates. Endpoints of this recursion include a
single all-false or all-true word, and both counts zero give the empty word.

Source: J. Erickson, Models of Computation, Fall 2014 lecture, compilation updated 28 December
2018, Lecture 8, §8.5, Post correspondence problem, p. 5,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the
candidate schedule census for the two unary tile types. -/
def schedules : Nat → Nat → List (List Bool)
  | 0,n => [List.replicate n true] | m+1,0 => [List.replicate (m+1) false]
  | m+1,n+1 => (schedules m (n+1)).map (false::·) ++ (schedules (m+1) n).map (true::·)

/-- **Every balanced index word uses the two primitive counts in a common multiple.**
For positive opposite discrepancies write $a=gA,b=gB$ with $A,B$ coprime. Equality
of the unary concatenations holds exactly for $tB$ false choices and $tA$ true choices.
The schedules for each $t$ are duplicate-free and number $\binom{tB+tA}{tB}$, and every
solution with multiple $t$ has length $t(A+B)$; the empty word is the case $t=0$.

Source: J. Erickson, Models of Computation, Fall 2014 lecture, compilation updated 28 December
2018, Lecture 8, §8.5, Post correspondence problem, p. 5,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
unrestricted correspondence. This classification and exact schedule count are for a two-tile
family, with the primitive ratio explicit. -/
theorem multiplicities (g A B u v : Nat) (hg : 0 < g) (hb : 0 < B) (cop : A.Coprime B) :
    (∀ s, (render (g*A) (g*B) u v s).1=(render (g*A) (g*B) u v s).2 ↔
      ∃ t, s ∈ schedules (t*B) (t*A)) ∧
    ∀ t, (schedules (t*B) (t*A)).Nodup ∧
      (schedules (t*B) (t*A)).length=(t*B+t*A).choose (t*B) ∧
      ∀ s ∈ schedules (t*B) (t*A), s.length=t*(A+B) := by
  have sizes (s : List Bool) : s.count false+s.count true=s.length := by
    induction s with | nil => rfl | cons k s ih => cases k <;> simp_all <;> omega
  have pure' (s : List Bool) (a : Bool) (n : Nat) :
      s=List.replicate n a ↔ s.count a=n ∧ s.count (!a)=0 := by
    induction s generalizing n with
    | nil => cases n <;> simp
    | cons b s ih => cases a <;> cases b <;> cases n <;> simp_all [List.replicate_succ]
  have words (m n : Nat) : (schedules m n).Nodup ∧ (schedules m n).length=(m+n).choose m ∧
      ∀ s, s ∈ schedules m n ↔ s.count false=m ∧ s.count true=n := by
    induction m,n using schedules.induct with
    | case1 n => simp [schedules,pure',and_comm]
    | case2 m => simp [schedules,pure']
    | case3 m n ih jh =>
      obtain ⟨dn,sz,mem⟩ := ih; obtain ⟨en,ez,jem⟩ := jh
      refine ⟨?_,?_,?_⟩
      · simp [schedules,List.nodup_append,List.Nodup.map List.cons_injective,dn,en]
      · simp only [schedules,List.length_append,List.length_map,sz,ez]
        rw [show m+1+n=m+(n+1) by omega,show m+1+(n+1)=(m+(n+1))+1 by omega]
        exact (Nat.choose_succ_succ ..).symm
      · intro s; cases s with
        | nil => simp [schedules]
        | cons b s => cases b <;> simp [schedules,mem,jem]
  have matchI (s : List Bool) : (render (g*A) (g*B) u v s).1=(render (g*A) (g*B) u v s).2 ↔
      s.count false*A=s.count true*B := by
    have counts (s : List Bool) (f : Bool → Nat) :
        (s.flatMap (fun b => List.replicate (f b) ())).length=
          s.count false*f false+s.count true*f true := by
      induction s with
      | nil => simp
      | cons k s ih => cases k <;> simp [ih,Nat.add_mul] <;> omega
    have unitEq (s t : List Unit) : s=t ↔ s.length=t.length := by
      constructor
      · exact congrArg List.length
      · intro e; apply List.ext_get e; intros; rfl
    rw [unitEq]; unfold render; simp only [counts, Bool.false_eq_true,ite_false,ite_true]
    constructor <;> intro h
    · apply Nat.eq_of_mul_eq_mul_left hg; nlinarith
    · nlinarith [congrArg (g*·) h]
  constructor
  · intro s; rw [matchI]; constructor
    · intro h; have dv : B ∣ s.count false := cop.symm.dvd_of_dvd_mul_right (h ▸ dvd_mul_left _ _)
      obtain ⟨t,e⟩ := dv; refine ⟨t,(words ..).2.2 _ |>.2 ⟨by simpa [Nat.mul_comm] using e,?_⟩⟩
      apply Nat.eq_of_mul_eq_mul_right hb; rw [←h,e]; ring
    · rintro ⟨t,ht⟩; obtain ⟨p,q⟩ := ((words ..).2.2 _).1 ht; rw [p,q]; ring
  · intro t; have ⟨dn,sz,mem⟩ := words (t*B) (t*A); refine ⟨dn,sz,?_⟩
    intro s hs; have ⟨p,q⟩ := (mem _).1 hs; rw [←sizes,p,q]; ring

/-- **The primitive length divided by the gcd is attained and minimal among nonempty words.**
For positive upper and lower discrepancies $a,b$, cancelling their common divisor leaves
minimum schedule length $a/\gcd(a,b)+b/\gcd(a,b)$. Arbitrary common tile base lengths do
not affect this minimum.

Source: J. Erickson, Models of Computation, Fall 2014 lecture, compilation updated 28 December
2018, Lecture 8, §8.5, Post correspondence problem, p. 5,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source poses
the general correspondence problem; this two-tile unary specialization and its minimum
length are derived here. -/
theorem shortest (a b u v : Nat) (pa : 0 < a) (pb : 0 < b) :
    IsLeast {n : Nat | ∃ s : List Bool, s≠[] ∧ s.length=n ∧
      (render a b u v s).1=(render a b u v s).2} (a/a.gcd b+b/a.gcd b) := by
  let g := a.gcd b; let A := a/g; let B := b/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ pa
  have ea : g*A=a := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have eb : g*B=b := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have hb : 0<B := Nat.pos_of_ne_zero (fun z => by rw [z,Nat.mul_zero] at eb; omega)
  obtain ⟨matchI,spec⟩ := multiplicities g A B u v hg hb (Nat.coprime_div_gcd_div_gcd hg)
  rw [ea,eb] at matchI
  have ⟨_,count,len⟩ := spec 1
  have ne : (schedules (1*B) (1*A))≠[] := by
    intro e; rw [e] at count; have := Nat.choose_pos (Nat.le_add_right (1*B) (1*A)); simp_all
  obtain ⟨s,mem⟩ := List.exists_mem_of_ne_nil _ ne
  constructor
  · refine ⟨s,?_,by simpa [A,B,g] using len _ mem,(matchI s).2 ⟨1,mem⟩⟩
    intro e; have l := len _ mem; rw [e,List.length_nil,Nat.one_mul] at l
    exact (Nat.ne_of_gt (Nat.add_pos_right A hb)) l.symm
  · rintro n ⟨w,nw,rfl,eq⟩; obtain ⟨t,ht⟩ := (matchI w).1 eq
    have l := (spec t).2.2 _ ht
    cases t with
    | zero => simp_all
    | succ t => change A+B≤_; rw [l,Nat.succ_mul]; omega

end UnaryDomino
