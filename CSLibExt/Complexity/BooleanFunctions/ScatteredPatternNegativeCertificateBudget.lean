/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Reveal budgets for excluding a scattered binary pattern -/

@[expose] public section
namespace SafeReveal

/-- **A hidden bit may take either value; a pinned bit must keep its specified value.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificates, p. 213, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
source gives bit certificates. The completion relation is local. Defined here. -/
def agrees : List (Option Bool) → List Bool → Prop
  | [],[] => True | m::ms,x::xs => (m=none ∨ m=some x) ∧ agrees ms xs | _,_ => False

/-- **A mask for a priced input may hide a bit for free or pay to expose its true value.**
The accumulated bill is counted exactly, before comparison to a budget.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificates, p. 213, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
book defines certificates. The priced mask relation is local. Defined here. -/
inductive Paid : List (Bool × Nat) → List (Option Bool) → Nat → Prop where
  | nil : Paid [] [] 0
  | hide {xs ms c} (b : Bool) (d : Nat) (t : Paid xs ms c) : Paid ((b,d)::xs) (none::ms) c
  | pin {xs ms c} (b : Bool) (d : Nat) (t : Paid xs ms c) : Paid ((b,d)::xs) (some b::ms) (d+c)

/-- **The feasible-budget recursion follows the adversary's fastest prefix match.**
An unpinned site can always consume the next required bit. If the actual bit is a
mismatch one can instead pay to hold the pattern cursor. Completing the pattern
at any clock defeats an absence certificate.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificates, p. 213, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
source gives the bit query model. This adversarial budget test is local. Defined here. -/
def budget : List (Bool × Nat) → List Bool → Nat → Prop
  | [],p,_ => p≠[] | _::_,[],_ => False
  | (b,d)::xs,a::p,k => budget xs p k ∨ b≠a ∧ d≤k ∧ budget xs (a::p) (k-d)

/-- **The recursion prices exactly the masks that exclude the pattern in every completion.**
The word and the pattern are fixed, but the unrevealed bits may be filled jointly
in any way. A paid match never improves an absence witness. Empty inputs and the
empty pattern have different base cases.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificates, p. 213, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
book gives certificates. The scattered-pattern budget equivalence is local. Proved here. -/
theorem exactBudget (x : List (Bool × Nat)) (p : List Bool) (k : Nat) :
    budget x p k ↔ ∃ m c,Paid x m c ∧ c≤k ∧ ∀ w,agrees m w → ¬p.Sublist w := by
  let blocks := fun m (p : List Bool) => ∀ w,agrees m w → ¬p.Sublist w
  have fill m : ∃ w,agrees m w := by
    induction m with
    | nil => exact ⟨[],trivial⟩
    | cons v m ih => obtain ⟨w,ok⟩ := ih; cases v with
      | none => exact ⟨false::w,Or.inl rfl,ok⟩ | some b => exact ⟨b::w,Or.inr rfl,ok⟩
  have advance (v : Option Bool) (m p : _) (a : Bool) : blocks (v::m) (a::p) ↔
      if v=none ∨ v=some a then blocks m p else blocks m (a::p) := by
    by_cases h : v=none ∨ v=some a
    · simp only [h,ite_true]; constructor
      · intro safe w ok bad; exact safe (a::w) ⟨h,ok⟩ (bad.cons_cons a)
      · intro safe w ok bad; cases w with
        | nil => contradiction
        | cons b w => exact safe w ok.2 bad.of_cons_cons
    · simp only [h,ite_false]; obtain ⟨b,rfl⟩ : ∃ b,v=some b := by cases v <;> simp_all
      have ne : a≠b := fun e => h (Or.inr (by rw [e]))
      constructor
      · intro safe w ok bad; exact safe (b::w) ⟨Or.inr rfl,ok⟩ (bad.cons b)
      · intro safe w ok bad; cases w with
        | nil => contradiction
        | cons c w => have bc := ok.1.resolve_left (by simp); have eq := Option.some.inj bc
                      subst c; exact safe w ok.2 ((List.cons_sublist_cons'.mp bad).resolve_right
                        (fun hb => ne hb.1))
  change budget x p k ↔ ∃ m c,Paid x m c ∧ c≤k ∧ blocks m p
  induction x generalizing p k with
  | nil => constructor
           · intro h; refine ⟨[],0,.nil,Nat.zero_le _,?_⟩; intro w ok sub
             cases w <;> simp_all [agrees,budget]
           · rintro ⟨m,c,paid,_,safe⟩; cases paid; intro eq; subst p; exact safe [] trivial .slnil
  | cons head xs ih => rcases head with ⟨b,d⟩; cases p with
    | nil => refine ⟨False.elim,?_⟩; rintro ⟨m,c,_,_,safe⟩
             obtain ⟨w,ok⟩ := fill m; exact safe w ok (List.nil_sublist _)
    | cons a p =>
      constructor
      · rintro (h|⟨ne,dk,h⟩)
        · obtain ⟨m,c,paid,le,safe⟩ := (ih p k).1 h
          exact ⟨none::m,c,.hide b d paid,le,(advance ..).2 (by simpa using safe)⟩
        · obtain ⟨m,c,paid,le,safe⟩ := (ih (a::p) _).1 h
          exact ⟨some b::m,d+c,.pin b d paid,by omega,(advance ..).2 (by simpa [ne] using safe)⟩
      · rintro ⟨m,c,paid,le,safe⟩; cases paid with
        | hide _ _ t => exact Or.inl ((ih p k).2 ⟨_,_,t,le,by simpa using (advance ..).1 safe⟩)
        | pin _ _ t => have s := (advance ..).1 safe; by_cases ne : b=a
                       · subst b; exact Or.inl ((ih p k).2 ⟨_,_,t,by omega,by simpa using s⟩)
                       · exact Or.inr ⟨ne,by omega,(ih (a::p) _).2
                           ⟨_,_,t,by omega,by simpa [ne] using s⟩⟩

end SafeReveal
