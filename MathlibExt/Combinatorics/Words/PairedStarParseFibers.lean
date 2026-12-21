/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Boundary choices in a paired regular expression -/

@[expose] public section
namespace PairStar

/-- **Normalize an outer-star parse into terminated runs and a trailing count.**
A missing natural encodes the standalone token $10$. A present $j$ encodes $j$ copies of
$10$ and then $00$. For each terminator record the preceding number of standalone tokens
and the number attached to that terminator; record any trailing standalones separately.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 2.14(2), p. 85,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>, gives the expression
$(((10)^*(00))\cup10)^*$ and asks for an NFA; the token encoding and this normalization are
defined here. -/
def group : List (Option Nat) → List (Nat × Nat) × Nat
  | [] => ([],0)
  | some j::s => let (l,n) := group s; ((0,j)::l,n)
  | none::s => match group s with
    | ([],n) => ([],n+1)
    | ((a,b)::l,n) => ((a+1,b)::l,n)

/-- **Reconstruct the original token parse without forgetting the chosen boundaries.**
Emit the loose $10$ tokens before the corresponding terminated block. After the last such
block only loose tokens remain, even if there were no terminators at all.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 2.14(2), p. 85,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>, gives the expression
$(((10)^*(00))\cup10)^*$ and asks for an NFA; this inverse is defined here. -/
def ungroup : List (Nat × Nat) → Nat → List (Option Nat)
  | [],n => List.replicate n none
  | (a,b)::l,n => List.replicate a none ++ some b :: ungroup l n

private theorem back (s : List (Option Nat)) : ungroup (group s).1 (group s).2 = s := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    cases h : group s with | mk l n =>
      rw [h] at ih; cases t with
      | some b => simpa [group,h,ungroup] using congrArg (some b::·) ih
      | none => cases l with
        | nil => simpa [group,h,ungroup,List.replicate_succ] using congrArg (none::·) ih
        | cons p l => rcases p with ⟨a,b⟩; simpa [group,h,ungroup,List.replicate_succ] using
                         congrArg (none::·) ih

private theorem front (l : List (Nat × Nat)) (n : Nat) : group (ungroup l n)=(l,n) := by
  induction l with
  | nil =>
    induction n with
    | zero => rfl
    | succ n ih => change group (List.replicate n none) = ([],n) at ih
                   simp [ungroup,List.replicate_succ,group,ih]
  | cons p l ih =>
    rcases p with ⟨a,b⟩; induction a with
    | zero => simp [ungroup,group,ih]
    | succ a ia => simp only [ungroup,List.replicate_succ,List.cons_append,group] at ia ⊢; rw [ia]

/-- **Possible boundary choices in a fixed paired word.**
The input is in run notation, giving the counts of $10$ before successive $00$ pairs.
A choice in $0,\ldots,r$ specifies how many of the $r$ copies are loose. A trailing run
has no choices and hence is not needed as an argument of the layout type.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 2.14(2), p. 85,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>, gives the expression
$(((10)^*(00))\cup10)^*$ and asks for an NFA; this layout type is defined here. -/
def Layout : List Nat → Type
  | [] => Unit
  | r::rs => Fin (r+1) × Layout rs

private def parts : (rs : List Nat) → Layout rs → List (Nat × Nat)
  | [],_ => []
  | r::rs,(j,t) => (j.val,r-j.val)::parts rs t
private def widths (l : List (Nat × Nat)) := l.map (fun p => p.1+p.2)
private theorem spec (rs : List Nat) : (∀ t, widths (parts rs t)=rs) ∧
    ∀ l, widths l=rs → ∃! t, parts rs t=l := by
  induction rs with
  | nil => simp [widths,parts,Layout]
  | cons r rs ih =>
    constructor
    · rintro ⟨j,t⟩; change (j.val+(r-j.val))::widths (parts rs t) = r::rs
      rw [ih.1 t]; congr 1; omega
    · intro l h; cases l with
      | nil => simp [widths] at h
      | cons p l =>
        obtain ⟨a,b⟩ := p; obtain ⟨eq,rest⟩ := List.cons.inj h
        change a+b=r at eq; obtain ⟨t,ht,uniq⟩ := ih.2 l rest
        refine ⟨(⟨a,by omega⟩,t),?_,?_⟩
        · simp [parts,ht]; omega
        · rintro ⟨j,v⟩ e; obtain ⟨head,tail⟩ := List.cons.inj e
          exact Prod.ext (Fin.ext (congrArg Prod.fst head)) (uniq v tail)

/-- **The layouts of a run list number the product of one plus each entry.**
The layouts of `rs` number the product of one plus each entry of `rs`, and reconstruction maps
them injectively onto exactly the token lists whose normalized run widths are `rs` and whose
trailing count is `n`. Each entry contributes independently; the trailing count contributes no
factor.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 2.14(2), p. 85,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>, gives the expression
$(((10)^*(00))\cup10)^*$ and asks for an NFA; the count of its layouts is derived here. -/
theorem ambiguity (rs : List Nat) (n : Nat) :
    Nat.card (Layout rs) = (rs.map (·+1)).prod ∧
    ∃ make : Layout rs → List (Option Nat), Function.Injective make ∧ ∀ s,
      (∃ t, make t=s) ↔ (group s).1.map (fun p => p.1+p.2)=rs ∧ (group s).2=n := by
  have card (z : List Nat) : Nat.card (Layout z) = (z.map (·+1)).prod := by
    induction z with | nil => simp [Layout] | cons a l ih => simp [Layout,Nat.card_prod,ih]
  refine ⟨card _,⟨fun t => ungroup (parts rs t) n,?_,?_⟩⟩
  · intro t u h; have e := congrArg group h; simp only [front,Prod.mk.injEq,and_true] at e
    obtain ⟨v,_,uniq⟩ := (spec rs).2 (parts rs u) ((spec rs).1 u)
    exact (uniq t e).trans (uniq u rfl).symm
  · intro s; constructor
    · rintro ⟨t,rfl⟩; rw [front]; exact ⟨(spec rs).1 t,rfl⟩
    · rintro ⟨h,q⟩; obtain ⟨t,ht,_⟩ := (spec rs).2 _ h
      exact ⟨t,by change ungroup (parts rs t) n = s; rw [ht,←q,back]⟩

/-- **Read the pair labels from run lengths.**
A false label ends a run; the trailing count has no terminator.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 2.14(2), p. 85,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>, gives the expression
$(((10)^*(00))\cup10)^*$ and asks for an NFA; this run encoding is defined here. -/
def runs : List Nat → Nat → List Bool
  | [],n => List.replicate n true
  | r::rs,n => List.replicate r true ++ false::runs rs n
/-- **Read pair labels directly from the original tokens.**
A standalone contributes one label, while a terminated block also emits its delimiter.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 2.14(2), p. 85,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>, gives the expression
$(((10)^*(00))\cup10)^*$ and asks for an NFA; this expansion is defined here. -/
def flat : List (Option Nat) → List Bool
  | [] => []
  | none::s => true::flat s
  | some j::s => List.replicate j true ++ false::flat s

/-- **The boundary normalization spells exactly the bits of the input parse.**
Each pair has second bit zero, so its first bit distinguishes $10$ from $00$. Reading
original parse tokens and then appending that zero to every pair yields precisely the
binary word reconstructed from the normalized terminated runs and trailing count.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 2.14(2), p. 85,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>, gives the expression
$(((10)^*(00))\cup10)^*$ and asks for an NFA; this spelling identity is proved here. -/
theorem spelling (s : List (Option Nat)) :
    (flat s).flatMap (fun b => [b,false]) =
    (runs ((group s).1.map (fun p => p.1+p.2)) (group s).2).flatMap (fun b => [b,false]) := by
  suffices h : flat s = runs ((group s).1.map (fun p => p.1+p.2)) (group s).2 by rw [h]
  induction s with
  | nil => rfl
  | cons v s ih =>
    cases h : group s with | mk l n =>
      rw [h] at ih
      cases v with
      | some k => simp [flat,group,h,runs,ih]
      | none =>
        cases l with
        | nil => simpa [flat,group,h,runs,List.replicate_succ] using congrArg (true::·) ih
        | cons p l =>
          obtain ⟨a,b⟩ := p
          simpa [flat,group,h,runs,Nat.succ_add,List.replicate_succ] using congrArg (true::·) ih

end PairStar
