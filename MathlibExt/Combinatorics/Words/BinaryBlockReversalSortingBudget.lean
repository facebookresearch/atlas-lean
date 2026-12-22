/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Sorting binary words by whole-block reversal -/

@[expose] public section
namespace ReverseRuns

/-- **A descent charges an adjacent one followed by zero.**
A preceding zero gives the count in the word itself.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
finite words. The binary descent counter is local. Defined here. -/
def dips (p : Bool) : List Bool → Nat
  | [] => 0 | x::w => (if p && !x then 1 else 0)+dips x w

/-- **A script may reverse one contiguous block per move.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
contiguous factors. Reversal schedules are local. Defined here. -/
inductive Moves : Nat → List Bool → List Bool → Prop
  | refl (w) : Moves 0 w w
  | step {l a r v k} : Moves k (l++a.reverse++r) v → Moves (k+1) (l++a++r) v

private def gap (a b : Bool) := if a=b then 0 else 1
private def path (a : Bool) : List Bool → Bool → Nat
  | [],b => gap a b | x::w,b => gap a x+path x w b

/-- **Exactly one reversal per initial one-to-zero boundary is necessary and sufficient.**
The target is all zero occurrences followed by all one occurrences. Positions inside
a reversed substring may move arbitrarily far; its length is not its price. Sorted,
empty and constant words need no reversals.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
indexed words. The reversal budget theorem is local. Proved here. -/
theorem distance (w : List Bool) (k : Nat) :
    let sorted := fun v : List Bool =>
      List.replicate (v.count false) false++List.replicate (v.count true) true
    (∃ j≤k,Moves j w (sorted w)) ↔ dips false w≤k := by
  intro sorted
  have gs (a b : Bool) : gap a b=gap b a := by cases a <;> cases b <;> rfl
  have join a l b r e : path a (l++b::r) e=path a l b+path b r e := by
    induction l generalizing a with | nil => rfl | cons x w ih => simp [path,ih,Nat.add_assoc]
  have rev w a b : path a w.reverse b=path b w a := by
    induction w generalizing a b with
    | nil => exact gs ..
    | cons x w ih => simp [List.reverse_cons,join,path,ih,Nat.add_comm,gs x b]
  have last w a b c : path a w b≤path a w c+1 := by
    induction w generalizing a with
    | nil => cases a <;> cases b <;> cases c <;> decide
    | cons x w ih => simp only [path]; have := ih x; omega
  have change' a w b : path a w b≤path b w a+2 := by
    cases w with
    | nil => simp only [path,gs a b]; omega
    | cons x w =>
      have h := last w x b a; have one : gap a x≤1 := by cases a <;> cases x <;> decide
      simp only [path]; omega
  have drop a l s r b : path a (l++s++r) b≤path a (l++s.reverse++r) b+2 := by
    induction l generalizing a with
    | nil => cases r with
      | nil => simpa [rev] using change' a s b
      | cons x w => simp [join,rev]; have h := change' a s x; omega
    | cons x l ih => simp only [List.cons_append,path]; have h := ih x; omega
  have count v a : path a v true=2*dips a v+(if a then 0 else 1) := by
    induction v generalizing a with
    | nil => cases a <;> decide
    | cons x w ih => simp only [path,dips,ih]; cases a <;> cases x <;> simp [gap] <;> omega
  have sorted0 v : dips false (sorted v)=0 := by
    have ones n a : dips a (List.replicate n true)=0 := by
      induction n generalizing a <;> simp_all [List.replicate_succ,dips]
    have zeros n m : dips false (List.replicate n false++List.replicate m true)=0 := by
      induction n <;> simp_all [List.replicate_succ,dips]
    exact zeros ..
  have lower {v u j} (m : Moves j v u) : dips false v≤dips false u+j := by
    induction m with
    | refl => omega
    | @step l a r v k _ ih =>
      have h := drop false l a r true; rw [count,count] at h
      simp only [Bool.false_eq_true,ite_false] at h; omega
  have ctx {v u j} (m : Moves j v u) (l r : List Bool) : Moves j (l++v++r) (l++u++r) := by
    induction m with
    | refl => exact .refl _
    | @step a b c t k _ ih =>
      simpa only [List.append_assoc] using Moves.step
         (l:=l++a) (a:=b) (r:=c++r) (by simpa [List.append_assoc] using ih)
  have trans {a b c i j} (h : Moves i a b) (v : Moves j b c) : Moves (i+j) a c := by
    induction h with
    | refl => simpa using v
    | step _ ih => simpa [Nat.succ_add] using Moves.step (ih v)
  have build (v : List Bool) (n : Nat) : Moves (dips (decide (0<n)) v) (List.replicate n true++v)
      (List.replicate (v.count false) false++List.replicate (n+v.count true) true) := by
    induction v generalizing n with
    | nil => simpa [dips] using Moves.refl (List.replicate n true)
    | cons x v ih => cases x with
      | true =>
        have h := ih (n+1); rw [show n+1+v.count true=n+(v.count true+1) by omega] at h
        simpa [List.replicate_succ',List.append_assoc,dips] using h
      | false =>
        let O := List.replicate n true; let Z := List.replicate (v.count false+1) false
        let T := List.replicate (v.count true) true
        have h := ctx (ih 0) (O++[false]) []
        have h' : Moves (dips false v) (O++false::v) (O++Z++T) := by
          simpa [O,Z,T,List.replicate_succ,List.append_assoc] using h
        cases n with
        | zero => simpa [O,Z,T,dips,List.replicate_succ] using h'
        | succ n =>
          have flip : Moves 1 (O++Z++T) (Z++O++T) := by
            simpa [O,Z,List.reverse_append,List.append_assoc] using
              Moves.step (l:=[]) (a:=O++Z) (r:=T) (Moves.refl (([]++(O++Z).reverse)++T))
          have e := trans h' flip
          have ot : O++T=List.replicate (n+1+v.count true) true := List.replicate_append_replicate
          rw [List.append_assoc,ot] at e; simpa [O,Z,dips,Nat.add_comm] using e
  constructor
  · rintro ⟨j,le,script⟩; have h := lower script; rw [sorted0] at h; omega
  · intro le; exact ⟨_,le,by simpa [sorted] using build w 0⟩

end ReverseRuns
