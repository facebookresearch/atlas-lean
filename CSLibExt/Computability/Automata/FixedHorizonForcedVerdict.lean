/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
import Mathlib.Tactic

/-! # Earliest decisive prefix at a fixed input horizon -/

@[expose] public section
namespace ForcedWindow

/-- **Compute a common verdict for all completions of an exact remaining length.**
Return none otherwise. A positive-length subtree is constant precisely
when its two successor subtrees return the same definite verdict.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.2, extended deterministic transitions, pp. 25–26,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This criterion uses
the two successor runs of the source automaton. -/
def forced {Q : Type*} (M : DFA Bool Q) [DecidablePred (· ∈ M.accept)] : Nat → Q → Option Bool
  | 0,q => some (decide (q ∈ M.accept))
  | n+1,q => let l := forced M n (M.step q false); let r := forced M n (M.step q true)
             if l=r then l else none

/-- **A forced verdict is the common verdict of all completions.** For every remaining length
$n$, state $s$ and verdict $v$, `forced M n s` is `some v` exactly when every word of length $n$
read from $s$ has verdict $v$.

Source: derived here. -/
theorem forced_eq_some_iff {Q : Type*} (M : DFA Bool Q) [DecidablePred (· ∈ M.accept)] (n : Nat)
    (s : Q) (v : Bool) : forced M n s=some v ↔
      ∀ z : List Bool, z.length=n → decide (M.evalFrom s z ∈ M.accept)=v := by
  induction n generalizing s with
  | zero => simp [forced]; rfl
  | succ n ih =>
    have split : (∀ z : List Bool, z.length=n+1 → decide (M.evalFrom s z ∈ M.accept)=v) ↔
        ∀ b, ∀ z : List Bool, z.length=n → decide (M.evalFrom (M.step s b) z ∈ M.accept)=v := by
      constructor
      · intro h b z len; exact h (b::z) (by simp [len])
      · intro h z len; cases z with
        | nil => simp at len
        | cons b z => exact h b z (by simpa using len)
    rw [split]; simp only [Bool.forall_bool,←ih,forced]; split <;> grind

/-- **Count letters consumed up to the first state with a forced final verdict.**
The unread suffix length is known, but its bits are not used to decide constancy. If the
current state is not decisive, consume the next actual letter and repeat at its successor.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.2, extended deterministic transitions, pp. 25–26,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is a stopping
rule derived here from extended deterministic transitions. -/
def stop {Q : Type*} (M : DFA Bool Q) [DecidablePred (· ∈ M.accept)] (q : Q) : List Bool → Nat
  | [] => 0 | b::w => if (forced M (w.length+1) q).isSome then 0 else 1+stop M (M.step q b) w

/-- **The first forced-prefix stop is correct and no shorter prefix suffices.**
Among words of this same length extending the observed prefix at the stopping point,
all have the actual word's verdict. At every earlier prefix some same-length completion
has the opposite verdict. This optimality concerns only sequential observation in prefix
order with known horizon, not arbitrary indexed queries.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.2, extended deterministic transitions, pp. 25–26,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The book defines the
verdict at the end of a run. The agreement over every unread completion and strict failure of
agreement before the returned index are proved here. -/
theorem earliest {Q : Type*} (M : DFA Bool Q) [DecidablePred (· ∈ M.accept)] (q : Q)
    (w : List Bool) :
    let d := stop M q w
    let ans := decide (M.evalFrom q w ∈ M.accept)
    let agree := fun k => ∀ z : List Bool, z.length=w.length-k →
      decide (M.evalFrom q (w.take k++z) ∈ M.accept)=ans
    d≤w.length ∧ agree d ∧ ∀ k<d, ¬agree k := by
  have spec := forced_eq_some_iff M
  dsimp only
  induction w generalizing q with
  | nil => simp [stop]
  | cons b w ih =>
    cases h : forced M (w.length+1) q with
    | some v =>
      have correct := (spec ..).1 h
      have actual := correct (b::w) (by simp)
      simpa [stop,h,←actual] using correct
    | none =>
      have ⟨le,agree,minimal⟩ := ih (M.step q b)
      simp only [stop,h,Option.isSome_none,Bool.false_eq_true,ite_false,List.length_cons]
      refine ⟨by omega,?_,?_⟩
      · intro z hz; rw [Nat.one_add,List.take_succ_cons,List.cons_append,DFA.evalFrom_cons]
        apply agree z; omega
      · intro k lt; cases k with
        | zero =>
          intro ag; have eq := (spec (w.length+1) q (decide (M.evalFrom q (b::w) ∈ M.accept))).2
          have := eq (fun z hz => ag z (by simpa using hz)); grind
        | succ k => intro ag; apply minimal k (by omega); intro z hz
                    exact ag z (by omega)

end ForcedWindow
