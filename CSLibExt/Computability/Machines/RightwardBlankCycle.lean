/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-! # Deciding whether a machine ever turns left -/

@[expose] public section
namespace RightwardCycle

/-- **Control behavior until the first left instruction.**
The step table may halt, move left, or write a letter and move right into a new control.
Halt and left terminate this observation. A right write affects the cell just left behind
and cannot influence any read before the first left instruction.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 7, §7.13, Theorem 19, p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the part of
the source machine observed by the decision procedure. -/
inductive Action (Q A : Type*) where
  | halt | left | right (next : Q) (written : A)
  deriving DecidableEq, Repr

/-- **Scan the finite input until a verdict or the first blank beyond it.**
The left alternative reports whether a left instruction was seen before exhausting input;
the right alternative returns control on reaching untouched blank tape. Halting is distinct
from a left instruction even at the first cell.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 7, §7.13, Theorem 19, p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture's
algorithm first simulates the rightward portion on the input. -/
def scan {Q A : Type*} (δ : Q → A → Action Q A) : Q → List A → Sum Bool Q
  | q,[] => .inr q
  | q,a::w => match δ q a with
    | .halt => .inl false | .left => .inl true | .right t _ => scan δ t w

private def follow {Q A} (δ : Q → A → Action Q A) (b : A) (q : Q) :=
  match δ q b with | .right t _ => t | _ => q
private def leftAt {Q A} (δ : Q → A → Action Q A) (b : A) (q : Q) :=
  match δ q b with | .left => true | _ => false

/-- **Finite first-left checker.**
If the input scan reaches blank tape, inspect at most as many blank control states as the
finite control has elements. Seen halt and left outcomes are absorbing for the blank scan.
The result is true exactly for an eventual left instruction, not for arbitrary termination.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 7, §7.13, Theorem 19, p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The finite bound
implements the repeated-blank-state argument of Theorem 19. -/
@[no_expose] def check {Q A : Type*} [Fintype Q] (δ : Q → A → Action Q A) (b : A) (q : Q)
    (w : List A) : Bool := match scan δ q w with
  | .inl v => v
  | .inr s => (List.range (Fintype.card Q)).any fun n => leftAt δ b ((follow δ b)^[n] s)

private theorem bounded {Q : Type*} [Fintype Q] (f : Q → Q) (P : Q → Prop) (s : Q)
    (h : ∃ n, P (f^[n] s)) : ∃ n < Fintype.card Q, P (f^[n] s) := by
  classical
  let n := Nat.find h
  have good : P (f^[n] s) := Nat.find_spec h
  have inj : Function.Injective (fun i : Fin (n+1) => f^[i.val] s) := by
    have sep (i j : Fin (n+1)) (lt : i < j) (e : f^[i.val] s = f^[j.val] s) : False := by
      let d := n-j.val
      have right : d+j.val = n := by dsimp [d]; omega
      have left : d+i.val < n := by dsimp [d]; omega
      have eq := congrArg (f^[d]) e
      rw [←Function.iterate_add_apply,←Function.iterate_add_apply,right] at eq
      exact Nat.find_min h left (eq ▸ good)
    intro i j e; rcases lt_trichotomy i j with lt|eq|gt
    · exact (sep i j lt e).elim
    · exact eq
    · exact (sep j i gt e.symm).elim
  have := Fintype.card_le_of_injective _ inj
  exact ⟨n,by simpa using this,good⟩

/-- **The bounded checker agrees with searching arbitrary finite rightward traces.**
Supply the finite input, initial control, blank symbol and a partial-motion table. A positive
answer is equivalent to seeing a left instruction on the input or after some finite number
of fresh blank reads. The latter search needs no a priori halting assumption. A right-only
infinite run and an ordinary halt both give false.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 7, §7.13, Theorem 19, p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This proves the
decidable behavior criterion at the level of the table, not a general-purpose halting test. -/
theorem criterion {Q A : Type*} [Fintype Q] (δ : Q → A → Action Q A) (b : A) (q : Q)
    (w : List A) : check δ b q w = true ↔
    match scan δ q w with
    | .inl answer => answer = true
    | .inr s => ∃ n : Nat, (match δ ((fun t => match δ t b with
        | .right u _ => u | _ => t)^[n] s) b with | .left => true | _ => false) = true := by
  cases h : scan δ q w with
  | inl ans => simp [check,h]
  | inr s =>
    simp only [check,h,List.any_eq_true,List.mem_range]
    change (∃ n < Fintype.card Q, leftAt δ b ((follow δ b)^[n] s) = true) ↔
      ∃ n, leftAt δ b ((follow δ b)^[n] s) = true
    exact ⟨fun ⟨n,_,g⟩ => ⟨n,g⟩,bounded (follow δ b) (fun t => leftAt δ b t = true) s⟩

end RightwardCycle
