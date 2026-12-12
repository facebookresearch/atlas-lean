/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Interaction of two inserted letters in a subsequence census -/

@[expose] public section
namespace InsertCross

/-- **A forced match consumes the next pattern letter or contributes nothing.**
The continuation counts embeddings of the unconsumed suffix.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
word positions. The forced-site operator is local. Defined here. -/
def takeSite {A : Type*} [DecidableEq A] (a : A) (f : List A → Nat) : List A → Nat
  | [] => 0 | x::xs => if a=x then f xs else 0

/-- **Ordinary positions may either be passed over or matched against the next letter.**
With the empty-suffix terminal condition this counts choices of named positions,
not just distinct spelled subsequences.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
ordered subsequences. The embedding census is local. Defined here. -/
def sweep {A : Type*} [DecidableEq A] : List A → (List A → Nat) → List A → Nat
  | [],f => f | x::xs,f => fun p => sweep xs f p+takeSite x (sweep xs f) p

/-- **The excess gain from two inserted letters counts exactly embeddings using both sites.**
The original text has three consecutive pieces; the insertions lie between them.
The mixed increment vanishes precisely when the pattern cannot be cut into three
embeddable pieces separated by the two designated letters in order. The inserted
symbols may coincide, and the two insertion cuts can be adjacent.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
finite word operations. The two-insertion excess is local. Proved here. -/
theorem interaction {A : Type*} [DecidableEq A] (u v w : List A) (a b : A) (p : List A) :
    let stop := fun l : List A => if l=[] then 1 else 0
    let N := fun s => sweep s stop p
    let extra := sweep u (takeSite a (sweep v (takeSite b (sweep w stop)))) p
    N (u++a::(v++b::w))+N (u++v++w)=N (u++a::(v++w))+N (u++v++b::w)+extra ∧
      (0<extra ↔ ∃ l m r,p=l++a::(m++b::r) ∧ l.Sublist u ∧ m.Sublist v ∧ r.Sublist w) := by
  intro stop N extra
  have lin a (f g : List A → Nat) p : takeSite a (fun t => f t+g t) p=
      takeSite a f p+takeSite a g p := by cases p <;> simp [takeSite]; split_ifs <;> omega
  have add (s : List A) (f g : List A → Nat) : sweep s (fun t => f t+g t)=
      fun t => sweep s f t+sweep s g t := by
    induction s with
    | nil => rfl
    | cons a s ih => funext t; simp only [sweep,ih,lin]; omega
  have app (s t : List A) f : sweep (s++t) f=sweep s (sweep t f) := by
    induction s with | nil => rfl | cons a s ih => simp only [List.cons_append,sweep,ih]
  have hit (s : List A) (f : List A → Nat) p :
      0<sweep s f p ↔ ∃ l r,p=l++r ∧ l.Sublist s ∧ 0<f r := by
    induction s generalizing p with
    | nil => simp [sweep]
    | cons c s ih =>
      constructor
      · intro h; change 0<sweep s f p+takeSite c (sweep s f) p at h
        by_cases hp : 0<sweep s f p
        · obtain ⟨l,r,e,ls,hr⟩ := (ih _).1 hp; exact ⟨l,r,e,ls.cons c,hr⟩
        · cases p with
          | nil => simp [takeSite] at h; omega
          | cons x xs => by_cases eq : c=x
                         · subst x; simp [takeSite] at h
                           obtain ⟨l,r,e,ls,hr⟩ := (ih xs).1 (h.resolve_left hp)
                           exact ⟨c::l,r,by rw [e]; rfl,ls.cons_cons c,hr⟩
                         · simp [takeSite,eq] at h; omega
      · rintro ⟨l,r,rfl,ls,hr⟩; cases ls with
        | cons _ h => have e := (ih _).2 ⟨_,_,rfl,h,hr⟩; dsimp only [sweep]; omega
        | cons_cons _ h =>
          have e := (ih _).2 ⟨_,_,rfl,h,hr⟩
          simp only [List.cons_append,sweep,takeSite,ite_true]; omega
  have force (a : A) (f : List A → Nat) q : 0<takeSite a f q ↔ ∃ s,q=a::s ∧ 0<f s := by
    cases q with
    | nil => simp [takeSite]
    | cons c q => by_cases e : a=c <;> simp_all [takeSite,eq_comm]
  constructor
  · dsimp only [N,extra]; simp only [app,sweep,add,lin]; omega
  · dsimp only [extra]; simp only [hit,force]; constructor
    · rintro ⟨l,_,rfl,lu,s,rfl,m,_,rfl,mv,t,rfl,r,q,rfl,rw,h⟩
      have e : q=[] := by by_contra ne; simp [stop,ne] at h
      subst q; exact ⟨l,m,r,by simp,lu,mv,rw⟩
    · rintro ⟨l,m,r,rfl,lu,mv,rw⟩
      exact ⟨l,_,rfl,lu,_,rfl,m,_,rfl,mv,_,rfl,r,[],by simp,rw,by simp [stop]⟩

end InsertCross
