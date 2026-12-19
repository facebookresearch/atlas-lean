/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Serial stack replacements with a single input-head charge -/

@[expose] public section
namespace StackBurst

/-- **Expand one annotated top replacement into a checked pop and unit pushes.**
Left instructions store the required old top and whether to advance the input. Right
instructions push one literal without advancing. Replacement letters are given from bottom
to top as in the book, while the actual stack list stores its top at the head.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.5, Definition 3.5.1 and stack-update convention, pp. 113–115,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This serializes the
source's word-valued replacement into unit stack edits. -/
def block {A : Type*} (m : (A × Bool) × List A) : List ((A × Bool) ⊕ A) :=
  .inl m.1 :: m.2.map Sum.inr

/-- **Run one unit operation on stack and input-head index.**
An absent or mismatching top makes a pop fail. Pushes are unconditional. Intermediate
empty stacks are permitted while executing a block, and are not machine halts.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.5, Definition 3.5.1 and stack-update convention, pp. 113–115,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is an
interpreter for the local stack projection, not a new PDA acceptance rule. -/
def unit {A : Type*} [DecidableEq A] : ((A × Bool) ⊕ A) → List A × Nat → Option (List A × Nat)
  | .inl _,([],_) => none
  | .inl (a,b),(x::s,i) => if x=a then some (s,i+b.toNat) else none
  | .inr a,(s,i) => some (a::s,i)

/-- **Run a source macro on the same local state.**
The macro replaces its expected top, retaining the unmodified tail. Its single input
movement is determined by the advance flag regardless of the replacement word length.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.5, Definition 3.5.1 and stack-update convention, pp. 113–115,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This records the
book's convention that the last supplied letter becomes top. -/
def macroStep {A : Type*} [DecidableEq A] (m : (A × Bool) × List A) :
    List A × Nat → Option (List A × Nat)
  | ([],_) => none
  | (x::s,i) => if x=m.1.1 then some (m.2.reverse++s,i+m.1.2.toNat) else none

/-- **All macro boundaries preserve the stack and consume the indicated input advances once.**
For any prefix list of source replacements, running the flattened unit instruction blocks
has exactly the same partial result as executing that prefix atomically. The number of
unit ticks is one per checked pop plus one per pushed letter. For a successful prefix the
head increment counts just its advance flags, including for empty and long replacements.
This concerns stack and head behavior, not checking the control or selecting a transition.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.5, Definition 3.5.1 and stack-update convention, pp. 113–115,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source defines
atomic PDA moves. The serialized trace and clock equalities are derived here under the
explicit intermediate-stack convention. -/
theorem serial {A : Type*} [DecidableEq A] (ms : List ((A × Bool) × List A)) (s : List A)
    (i : Nat) :
    (ms.flatMap block).foldlM (fun z e => unit e z) (s,i) =
      ms.foldlM (fun z m => macroStep m z) (s,i) ∧
    (ms.flatMap block).length=ms.length+(ms.map (fun m => m.2.length)).sum ∧
    ∀ u j, ms.foldlM (fun z m => macroStep m z) (s,i)=some (u,j) →
      j=i+(ms.filter (fun m => m.1.2)).length := by
  have pushes (w t : List A) (h : Nat) : (w.map Sum.inr).foldlM (fun z e => unit e z) (t,h)=
      some (w.reverse++t,h) := by
    induction w generalizing t with
    | nil => rfl
    | cons a w ih => simpa [unit,List.reverse_cons,List.append_assoc] using ih (a::t)
  have one (m : (A × Bool) × List A) (t : List A) (h : Nat) :
      (block m).foldlM (fun z e => unit e z) (t,h)=macroStep m (t,h) := by
    cases t with
    | nil => simp [block,unit,macroStep]
    | cons a t =>
      by_cases eq : a=m.1.1
      · simpa [block,macroStep,unit,eq] using pushes m.2 t (h+m.1.2.toNat)
      · simp [block,macroStep,unit,eq]
  induction ms generalizing s i with
  | nil => simp
  | cons m ms ih =>
    refine ⟨?_,?_,?_⟩
    · rw [List.flatMap_cons,List.foldlM_append,one]; simp only [List.foldlM_cons]
      cases e : macroStep m (s,i) with
      | none => rfl
      | some p => rcases p with ⟨t,h⟩; exact (ih t h).1
    · simp [block,(ih s i).2.1]; omega
    · intro u j h; cases s with
      | nil => simp [macroStep] at h
      | cons a s =>
        by_cases eq : a=m.1.1
        · have t := (ih (m.2.reverse++s) (i+m.1.2.toNat)).2.2 u j (by simpa [macroStep,eq] using h)
          cases e : m.1.2 <;> simp [e] at * <;> omega
        · simp [macroStep,eq] at h

end StackBurst
