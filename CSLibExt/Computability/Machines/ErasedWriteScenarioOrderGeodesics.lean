/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Paths between schedules of colored tape writes -/

@[expose] public section
namespace WriteFiber

/-- **The most recent enabled write supplies the observed symbol.**
An observation can disable different operations on different cells. Schedules
list the most recent operation first. A value need not identify its writer.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies addressed tape updates. The snapshot semantics is local. Defined here. -/
def readout {V : Type*} (op : Nat → Option V) : List Nat → Option V
  | [] => none | a::t => (op a).orElse fun _ => readout op t

/-- **Count pairs still reversed relative to their target priorities.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
ordered operations. The disagreement count is local. Defined here. -/
def inversions : List Nat → Nat
  | [] => 0 | a::t => t.countP (fun b => decide (b<a))+inversions t

/-- **A schedule path swaps adjacent operations and stays inside its observation constraints.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape operations. The constrained reordering path is local. Defined here. -/
inductive Path (safe : List Nat → Prop) : List Nat → List Nat → Nat → Prop
  | done {w} (ok : safe w) : Path safe w w 0
  | move {u v a b w n} (ne : a ≠ b) (ok : safe (u++a::b::v)) (next : Path safe (u++b::a::v) w n) :
      Path safe (u++a::b::v) w (n+1)

private theorem delta u a b v : inversions (u++a::b::v)+ (if a<b then 1 else 0)=
    inversions (u++b::a::v)+(if b<a then 1 else 0) := by
  induction u with
  | nil => simp [inversions,List.countP_cons]; omega
  | cons t u ih =>
    simp only [List.cons_append,inversions,List.countP_append,List.countP_cons] at *; omega

private theorem progress (cur dst : List Nat) (perm : cur.Perm dst) (sorted : dst.Pairwise (· < ·))
    (ne : cur ≠ dst) : ∃ u a b v,cur=u++a::b::v ∧ b<a ∧ ∀ op : Nat → Option Nat,
      readout op cur=readout op dst → readout op (u++b::a::v)=readout op dst := by
  induction dst generalizing cur with
  | nil => exact False.elim (ne perm.eq_nil)
  | cons x xs ih =>
    obtain ⟨lo,tail⟩ := List.pairwise_cons.mp sorted
    by_cases eq : ∃ s,cur=x::s
    · obtain ⟨s,rfl⟩:=eq
      obtain ⟨u,a,b,v,hs,ba,keep⟩:=ih s (perm.cons_inv) tail (fun h => ne (h ▸ rfl))
      refine ⟨x::u,a,b,v,by simp [hs],ba,?_⟩; intro op obs
      cases h : op x with
      | none => simpa [readout,h] using keep op (by simpa [readout,h] using obs)
      | some _ => simp [readout,h]
    · have mem : x ∈ cur := perm.mem_iff.mpr (by simp)
      obtain ⟨l,v,cl,nx⟩:=List.eq_append_cons_of_mem mem
      have non : l≠[] := by intro e; exact eq ⟨v,by simpa [e] using cl⟩
      let a:=l.getLast non; let u:=l.dropLast
      have split : u++[a]=l := List.dropLast_append_getLast non
      have cu : cur=u++a::x::v := by rw [cl,←split,List.append_assoc]; rfl
      have am : a ∈ cur := by rw [cu]; simp
      have ax : a≠x := by intro e; apply nx; rw [←split]; simp [e]
      have lt := lo a (List.mem_cons.mp (perm.mem_iff.mp am) |>.resolve_left ax)
      refine ⟨u,a,x,v,cu,lt,?_⟩; intro op obs
      have cat (p s : List Nat) : readout op (p++s)=
          (readout op p).orElse (fun _ => readout op s) := by
        induction p with | nil => rfl | cons z p ih => cases h : op z <;> simp [readout,h,ih]
      rw [cu,cat] at obs; rw [cat]; cases h : readout op u with
      | some val => simpa [h] using obs
      | none => cases e : op x with
        | none => simpa [readout,h,e] using obs
        | some val => simp [readout,e]

/-- **Compatible write orders are joined by a shortest path retaining all common readings.**
Name the operations by their target ranks. Every observation on which the two
orders agree remains unchanged throughout one adjacent-exchange path. Its
length is the number of reversed pairs; even without snapshot constraints a
shorter path cannot reach the target. Pair precedences shared by both orders
can be observed by giving their two writers different values on a separate cell.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
tape updates. The simultaneous observation-preserving shortest path is local. Proved here. -/
theorem geodesic (cur dst : List Nat) (perm : cur.Perm dst) (sorted : dst.Pairwise (· < ·)) :
    let safe := fun w => ∀ op : Nat → Option Nat,readout op cur=readout op dst →
      readout op w=readout op dst
    Path safe cur dst (inversions cur) ∧ ∀ n,Path (fun _ => True) cur dst n → inversions cur≤n := by
  intro safe
  have zero (w : List Nat) (h : w.Pairwise (·<·)) : inversions w=0 := by
    induction w with
    | nil => rfl
    | cons a w ih => obtain ⟨head,tail⟩:=List.pairwise_cons.mp h
                     rw [inversions,ih tail,add_zero,List.countP_eq_zero]; intro b m
                     simp [show ¬b<a from (head b m).not_gt]
  have go w (pm : w.Perm dst) (v : safe w) : Path safe w dst (inversions w) := by
    generalize eq : inversions w=k; induction k using Nat.strong_induction_on generalizing w with
    | ind k ih =>
      by_cases same : w=dst; · subst w; rw [←eq,zero dst sorted]; exact .done v
      obtain ⟨u,a,b,t,rfl,ba,keep⟩:=progress w dst pm sorted same
      have d : inversions (u++a::b::t)=inversions (u++b::a::t)+1 := by
        simpa [ba,ba.not_gt] using delta u a b t
      have p := (List.Perm.swap a b t).append_left u; have vn : safe (u++b::a::t) :=
        fun op h => keep op (v op h)
      rw [←eq,d]; exact .move ba.ne' v (ih _ (by omega) _ (p.trans pm) vn rfl)
  refine ⟨go cur perm (fun _ h => h),?_⟩; intro n route
  have bound {u v n} (r : Path (fun _ => True) u v n) : inversions u ≤ inversions v+n := by
    induction r with
    | done => omega
    | @move u v a b t n _ _ _ ih => have d:=delta u a b v; split_ifs at d <;> omega
  simpa [zero dst sorted] using bound route

/-- **A cheapest loss of certainty has a rival differing in just one neighboring pair.**
Give an arbitrary finite family of colored reads a price each. An order other
than the given one is affordable exactly when interchanging one adjacent pair
is affordable. A read common to the two original schedules cannot be damaged
by that witness. The operations are numbered in reference order.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
tape writes. The adjacent witness for a partial observation family is local. Proved here. -/
theorem price {J : Type*} [Fintype J] (op : J → Nat → Option Nat) (fee : J → Nat)
    (ref : List Nat) (order : ref.Pairwise (· < ·)) (B : Nat) :
    let bill := fun w => ∑ j,if readout (op j) w=readout (op j) ref then 0 else fee j
    (∃ w,w.Perm ref ∧ w≠ref ∧ bill w≤B) ↔
      ∃ u a b v,ref=u++a::b::v ∧ a≠b ∧ bill (u++b::a::v)≤B := by
  intro bill; constructor
  · rintro ⟨w,pm,ne,cap⟩; let good := fun t => ∀ o : Nat → Option Nat,
      readout o w=readout o ref → readout o t=readout o ref
    have last {s t n} (r : Path good s t n) : s=t ∨
        ∃ u a b v,t=u++a::b::v ∧ a≠b ∧ good (u++b::a::v) := by
      induction r with
      | done => exact Or.inl rfl
      | @move u v a b t n neq ok rest ih =>
        rcases ih with eq|e; · exact Or.inr ⟨u,b,a,v,eq.symm,neq.symm,ok⟩
        exact Or.inr e
    obtain ⟨u,a,b,v,eq,ab,ok⟩ := (last (geodesic w ref pm order).1).resolve_left ne
    refine ⟨u,a,b,v,eq,ab,le_trans ?_ cap⟩; apply Finset.sum_le_sum; intro j _
    by_cases h : readout (op j) w=readout (op j) ref
    · simp [h,ok _ h]
    · simp [h]; split_ifs <;> omega
  · rintro ⟨u,a,b,v,rfl,ne,cap⟩; refine ⟨_,(List.Perm.swap a b v).append_left u,?_,cap⟩
    intro eq; exact ne (List.cons.inj (List.append_cancel_left eq)).1.symm

end WriteFiber
