/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Infix
import Mathlib.Tactic

/-! # Greedy blocks certifying subsequence-minimal absence -/

@[expose] public section
namespace AbsentBlocks

/-- **A greedy cut consumes the shortest prefix ending with the requested letter.**
It returns the whole consumed block and the untouched suffix. An absent letter gives
no cut, even if the input is empty.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
order-preserving subsequences. Defined here. -/
def cut {A : Type*} [DecidableEq A] (a : A) : List A → Option (List A × List A)
  | [] => none
  | b::s => if b=a then some ([b],s) else (cut a s).map (fun p => (b::p.1,p.2))

/-- **Every next pattern letter must occur in the block consumed by the preceding letter.**
A final singleton succeeds precisely when it is absent from the remaining host. The
empty pattern is not absent. All cuts are taken from the unused suffix, so the scan
never restarts from the beginning of the text.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the subsequence relation. Defined here. -/
def check {A : Type*} [DecidableEq A] : List A → List A → Bool
  | [],_ => false
  | [a],w => decide (a ∉ w)
  | a::b::p,w => match cut a w with
    | none => false | some (v,t) => decide (b ∈ v) && check (b::p) t

/-- **The greedy block test recognizes exactly the minimal absent subsequences.**
The pattern must fail to embed in the host, yet every strict subsequence of the
pattern must embed. This is minimality under deletion, not least length. Equivalently
it suffices to check each single deletion. The recurrence further replaces those
separate embedding tests by membership of consecutive letters in first-hit blocks.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
subsequences. The minimality test is local. Proved here. -/
theorem minimal {A : Type*} [DecidableEq A] (v w : List A) :
    let small := fun (p t : List A) => ¬p.Sublist t ∧ ∀ s,s.Sublist p → s≠p → s.Sublist t
    (check v w=true ↔ small v w) ∧
    (small v w ↔ ¬v.Sublist w ∧ ∀ a (u t : List A),v=u++a::t → (u++t).Sublist w) := by
  intro small
  have absent (a : A) (s : List A) : cut a s=none ↔ a ∉ s := by
    induction s with
    | nil => simp [cut]
    | cons b s ih => by_cases e : b=a <;> simp_all [cut,eq_comm]
  have specs (a : A) (s v t : List A) (hit : cut a s=some (v,t)) :
      s=v++t ∧ a ∈ v ∧ ∀ r,(a::r).Sublist s ↔ r.Sublist t := by
    induction s generalizing v t with
    | nil => simp [cut] at hit
    | cons b s ih => by_cases eq : b=a
                     · have pair : ([a],s)=(v,t) := by simpa [cut,eq] using hit
                       obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair; simp [eq]
                     · cases k : cut a s with
                       | none => simp [cut,eq,k] at hit
                       | some pair =>
                        obtain ⟨u,z⟩ := pair
                        have pair : (b::u,z)=(v,t) := by simpa [cut,eq,k] using hit
                        obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
                        obtain ⟨rfl,am,f⟩ := ih _ _ k; refine ⟨rfl,by simp [am],?_⟩; intro r
                        rw [List.sublist_cons_iff]; simp [Ne.symm eq,f]
  have lift (a : A) (p t : List A) : small (a::p) t ↔ ¬(a::p).Sublist t ∧ p.Sublist t ∧
      ∀ u,u.Sublist p → u≠p → (a::u).Sublist t := by
    constructor
    · rintro ⟨no,all'⟩; refine ⟨no,all' p (List.sublist_cons_self ..) (by simp),?_⟩
      intro u h ne; exact all' _ (h.cons_cons _) (by simpa using ne)
    · rintro ⟨no,pok,all'⟩; refine ⟨no,?_⟩; intro u sub ne
      rcases List.sublist_cons_iff.mp sub with h|⟨r,rfl,h⟩; · exact h.trans pok
      exact all' _ h (by simpa using ne)
  have ends (b : A) (r s t : List A) (no : ¬(b::r).Sublist t) (ok : r.Sublist t) :
      (b::r).Sublist (s++t) ↔ b ∈ s := by
    induction s with
    | nil => simp [no]
    | cons a s ih => rw [List.cons_append,List.sublist_cons_iff]; by_cases eq : a=b
                     · subst a; simp [ok.trans (List.sublist_append_right s t)]
                     · simp [Ne.symm eq,ih]
  have scan (v w) : check v w=true ↔ small v w := by
    induction v,w using check.induct with
    | case1 w => simp [check,small]
    | case2 a w => simp [check,small,List.sublist_singleton]
    | case3 a b p w eq =>
      rw [check,eq]; simp only [Bool.false_eq_true,false_iff]; intro h
      have e := (lift _ _ _).1 h; have m := e.2.2 [] (by simp) (by simp)
      exact (absent a w).1 eq (by simpa using m)
    | case4 a b p w z t eq ih =>
      rw [check,eq]; simp only [Bool.and_eq_true,decide_eq_true_eq,ih]; rw [lift a (b::p) w]
      obtain ⟨decomp,_,f⟩ := specs _ _ _ _ eq; constructor
      · rintro ⟨bm,no,proper⟩; refine ⟨fun h => no ((f _).1 h),?_,?_⟩
        · rw [decomp]; have m := proper p (List.sublist_cons_self ..) (by simp)
          exact (ends _ _ _ _ no m).2 bm
        · intro u h ne; exact (f _).2 (proper _ h ne)
      · rintro ⟨no,hit,proper⟩; have nt : ¬(b::p).Sublist t := fun h => no ((f _).2 h)
        have all' (u) (h : u.Sublist (b::p)) (ne : u≠b::p) := (f _).1 (proper u h ne)
        have short := all' p (List.sublist_cons_self ..) (by simp)
        exact ⟨(ends _ _ _ _ nt short).1 (decomp ▸ hit),nt,all'⟩
  have deleteOne {s v : List A} (sub : s.Sublist v) (ne : s≠v) :
      ∃ a u t,v=u++a::t ∧ s.Sublist (u++t) := by
    induction sub with
    | slnil => contradiction
    | cons a h => exact ⟨a,[],_,rfl,h⟩
    | cons_cons a h ih => obtain ⟨b,u,t,rfl,m⟩ := ih (by simpa using ne)
                          exact ⟨b,a::u,t,rfl,m.cons_cons _⟩
  refine ⟨scan ..,?_⟩; constructor
  · rintro ⟨no,proper⟩; refine ⟨no,?_⟩; rintro a u t rfl
    exact proper _ ((List.sublist_cons_self a t).append_left u) (by simp)
  · rintro ⟨no,del⟩; refine ⟨no,?_⟩; intro s sub ne; obtain ⟨a,u,t,e,m⟩ := deleteOne sub ne
    exact m.trans (del _ _ _ e)

end AbsentBlocks
