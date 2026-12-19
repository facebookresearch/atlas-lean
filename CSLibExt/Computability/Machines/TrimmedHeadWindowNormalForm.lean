/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Blank padding on the two sides of a finite tape window -/

@[expose] public section
namespace TrimWindow

/-- **Trim all blank symbols beyond the last nonblank entry on one side of the head.**
Entries are in increasing distance from the head; interior blanks remain real positions.
The empty side is the normal form of any side containing only blanks.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.6, two-way infinite tape and sentinels, pp. 10–11,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
windows on a two-sided tape. Defined here. -/
def trim {A : Type*} [DecidableEq A] (blank : A) : List A → List A
  | [] => [] | a::s => let t := trim blank s; if a=blank ∧ t=[] then [] else a::t

/-- **Normalize a pointed window without dropping its scanned symbol.**
The window consists of the left side (nearest first), the scanned symbol and the right
side (nearest first). A missing entry is blank. There is no absolute tape origin in this
encoding; observations are relative to the head.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.6, two-way infinite tape and sentinels, pp. 10–11,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
windows on a two-sided tape. Defined here. -/
def normal {A : Type*} [DecidableEq A] (blank : A) (w : List A × A × List A) :=
  (trim blank w.1,w.2.1,trim blank w.2.2)

/-- **Head-relative observations identify exactly the windows with equal normal forms.**
Every representative is a normal form with two blank tails, one per side. With $e$ spare
cells the same pointed tape has exactly $e+1$ representatives of that total excess size.
These are distinguished by the length of the left tail; in particular the representative
with zero spare cells is unique.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.6, two-way infinite tape and sentinels, pp. 10–11,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
windows on a two-sided tape. Proved here. -/
theorem padding {A : Type*} [DecidableEq A] (b : A) (w v : List A × A × List A) (e : Nat) :
    let obs := fun (s : List A) (i : Nat) => s[i]?.getD b
    let n := normal b w
    let reps := (List.range (e+1)).map (fun i =>
      (n.1++List.replicate i b,n.2.1,n.2.2++List.replicate (e-i) b))
    ((normal b v=n) ↔ v.2.1=w.2.1 ∧ obs v.1=obs w.1 ∧ obs v.2.2=obs w.2.2) ∧
    reps.Nodup ∧ reps.length=e+1 ∧ (v ∈ reps ↔ normal b v=n ∧
      v.1.length+v.2.2.length=n.1.length+n.2.2.length+e) := by
  intro obs n reps
  have tails (s : List A) : ∃ m, s=trim b s++List.replicate m b := by
    induction s with
    | nil => exact ⟨0,rfl⟩
    | cons a s ih => obtain ⟨m,eq⟩ := ih; by_cases z : a=b ∧ trim b s=[]
                     · obtain ⟨rfl,h⟩ := z; refine ⟨m+1,?_⟩; simp_all [trim,List.replicate_succ]
                     · refine ⟨m,?_⟩; simp only [trim,ite_eq_right z,List.cons_append]
                       exact congrArg (a::·) eq
  have add (s : List A) (m : Nat) : trim b (s++List.replicate m b)=trim b s := by
    induction s with
    | nil => induction m <;> simp_all [trim,List.replicate_succ]
    | cons a s ih => simp [trim,ih]
  have idem (s : List A) : trim b (trim b s)=trim b s := by
    obtain ⟨m,eq⟩ := tails s; exact (add (trim b s) m).symm.trans (congrArg (trim b) eq.symm)
  have blankObs (s : List A) (m i : Nat) : obs (s++List.replicate m b) i=obs s i := by
    dsimp [obs]; rw [List.getElem?_append]
    split <;> simp_all [List.getElem?_replicate]; split <;> rfl
  have obsTrim (s : List A) : obs s=obs (trim b s) := by
    obtain ⟨m,eq⟩ := tails s; funext i; conv_lhs => rw [eq]; exact blankObs ..
  have reverse (s t : List A) (h : obs s=obs t) : trim b s=trim b t := by
    induction s generalizing t with
    | nil => induction t with
             | nil => rfl
             | cons a t ih => have a' := congrFun h 0
                              have tail : obs []=obs t := funext (fun i => congrFun h (i+1))
                              have htrim := ih tail; change []=trim b t at htrim
                              change b=a at a'; subst a; simp [trim,←htrim]
    | cons a s ih => cases t with
      | nil => have a' := congrFun h 0
               have tail : obs s=obs [] := funext (fun i => congrFun h (i+1))
               have e := ih [] tail; change a=b at a'; simp_all [trim]
      | cons c t => have eq := congrFun h 0; change a=c at eq
                    have tail : obs s=obs t := funext (fun i => congrFun h (i+1))
                    simp [trim,eq,ih t tail]
  have iffSide (s t : List A) : trim b s=trim b t ↔ obs s=obs t :=
    ⟨fun eq => (obsTrim s).trans ((congrArg obs eq).trans (obsTrim t).symm),reverse s t⟩
  obtain ⟨l,c,r⟩ := v
  refine ⟨by simp [n,normal,iffSide,and_left_comm],?_,by simp [reps],?_⟩
  · apply List.Nodup.map_on _ List.nodup_range; intro i hi j hj eq
    have len := congrArg (fun x : List A × A × List A => x.1.length) eq; simp at len; omega
  · constructor
    · intro mem; obtain ⟨i,hi,eq⟩ := List.mem_map.mp mem; cases eq
      have le : i≤e := by simpa using hi
      simp [n,normal,add,idem]; omega
    · rintro ⟨eq,len⟩; have ⟨a,el⟩ := tails l; have ⟨d,er⟩ := tails r
      change (trim b l,c,trim b r)=(trim b w.1,w.2.1,trim b w.2.2) at eq
      obtain ⟨hl,eq₂⟩ := Prod.mk.inj eq; obtain ⟨hc,hr⟩ := Prod.mk.inj eq₂
      have left := congrArg List.length el; have right := congrArg List.length er
      simp only [List.length_append,List.length_replicate] at left right
      dsimp [n,normal] at len; rw [hl] at left; rw [hr] at right
      apply List.mem_map.mpr; refine ⟨a,by simp; omega,?_⟩
      have num : e-a=d := by omega
      simp only [n,normal,←hl,←hr,←hc,num,←el,←er]

end TrimWindow
