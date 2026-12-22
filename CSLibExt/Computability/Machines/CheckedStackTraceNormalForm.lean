/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Infix
import Mathlib.Tactic

/-! # Required and produced prefixes of a checked stack trace -/

@[expose] public section
namespace StackTraceNF

/-- **Each event in a trace is either a push of a return label or a checked pop of an expected
label.**
The stack top is at the left. A pop fails on an empty stack or a different stored label.
Specifying the expected label records the return destination of the proposed trace.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.7, definition of recursive automata, pp. 12–13,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This projects calls
and returns to the saved return-state stack. -/
inductive Event (A : Type*) where | push (a : A) | pop (a : A)
  deriving Repr, DecidableEq

/-- **Execute a proposed checked trace on the given initial stack.**
Successful execution returns the residual stack; a failed return aborts the whole trace.
No condition on input consumption or transitions inside a module is tested.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.7, definition of recursive automata, pp. 12–13,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
the return-stack operations; destination checks are explicit here. -/
def run {A : Type*} [DecidableEq A] : List (Event A) → List A → Option (List A)
  | [],s => some s
  | .push a::w,s => run w (a::s)
  | .pop _::_,[] => none
  | .pop a::w,b::s => if a=b then run w s else none

/-- **Compile every successful trace into one stack-prefix replacement.**
Read backwards from the identity replacement. A checked pop adds an input requirement.
A push cancels the first pending requirement when labels agree, makes the trace impossible
on disagreement, and otherwise survives beneath the already produced output prefix.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.7, definition of recursive automata, pp. 12–13,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This normal form is
constructed here for the annotated stack operations. -/
def compile {A : Type*} [DecidableEq A] : List (Event A) → Option (List A × List A)
  | [] => some ([],[])
  | .pop a::w => (compile w).map (fun (r,p) => (a::r,p))
  | .push a::w => do
    let (r,p) ← compile w
    match r with
    | [] => return ([],p++[a])
    | b::s => if a=b then return (s,p) else none

private def useNF {A : Type*} [DecidableEq A] (p : List A) : List A → List A → Option (List A)
  | [],s => some (p++s) | _::_,[] => none
  | a::r,b::s => if a=b then useNF p r s else none

/-- **The normal form describes every run and is uniquely determined by its action.**
If the compiler fails, no initial stack can make the trace succeed. Otherwise its action
is exactly to replace a required prefix by a produced prefix and leave an arbitrary tail
unchanged. Two such prefix pairs induce identical successful input/output relations only
when both components agree, including for the empty trace.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.7, definition of recursive automata, pp. 12–13,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. These are the
semantics and uniqueness of the annotated stack projection, not a sufficiency statement about
reachability of a trace in the whole recursive automaton. -/
theorem exactAction {A : Type*} [DecidableEq A] (w : List (Event A)) :
    (∀ x y, run w x=some y ↔ ∃ r p t, compile w=some (r,p) ∧ x=r++t ∧ y=p++t) ∧
    ∀ r p s q : List A, (∀ x y : List A,
      (∃ t, x=r++t ∧ y=p++t) ↔ ∃ t, x=s++t ∧ y=q++t) → r=s ∧ p=q := by
  have exec (v : List (Event A)) (x : List A) : run v x=(compile v).bind
      (fun (r,p) => useNF p r x) := by
    induction v generalizing x with
    | nil => rfl
    | cons e v ih =>
      cases h : compile v with
      | none => cases e <;> cases x <;> simp [run,compile,h,ih]
      | some rp => obtain ⟨r,p⟩ := rp; cases e with
        | push a => cases r with
          | nil => simp [run,compile,h,ih,useNF,List.append_assoc]
          | cons b r => by_cases eq : a=b <;> simp [run,compile,h,ih,useNF,eq,Ne.symm]
        | pop a => cases x with
          | nil => simp [run,compile,h,useNF]
          | cons b x => by_cases eq : a=b <;> simp [run,compile,h,ih,useNF,eq]
  have spec (p r x y : List A) : useNF p r x=some y ↔ ∃ t, x=r++t ∧ y=p++t := by
    induction r generalizing x with
    | nil => simp [useNF,eq_comm]
    | cons a r ih => cases x with
      | nil => simp [useNF]
      | cons b x => by_cases e : a=b <;> simp [useNF,e,ih,eq_comm (a:=b) (b:=a)]
  constructor
  · intro x y; rw [exec]; cases h : compile w with
    | none => simp
    | some rp => rcases rp with ⟨r,p⟩; simp [spec]
  · intro r p s q same
    obtain ⟨a,ha,hp⟩ := (same r p).1 ⟨[],by simp,by simp⟩
    obtain ⟨b,hb,hq⟩ := (same s q).2 ⟨[],by simp,by simp⟩
    have la := congrArg List.length ha; have lb := congrArg List.length hb
    simp only [List.length_append] at la lb
    have z : a=[] := List.length_eq_zero_iff.mp (by omega); subst a; simpa using And.intro ha hp

end StackTraceNF
