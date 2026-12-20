/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Relation
public import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! # Removing the preliminary order check from a three-symbol marking machine -/

@[expose] public section
namespace TripleMark

/-- **The three possible unmarked tape symbols.**
A completed pass can be described after suppressing all marked cells. The return sweep
changes no symbol, so the second stage starts the next pass on this remaining list.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§4.2.3, Stages 1 and 2, pp. 143–145,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The marking machine
uses these input symbols and a separate mark on its tape. -/
inductive Letter where | a | b | c deriving DecidableEq, Repr
open Letter

private def afterB : List Letter → Option (List Letter)
  | b::w => (afterB w).map (b::·)
  | c::w => some w
  | _ => none
private def afterA : List Letter → Option (List Letter)
  | a::w => (afterA w).map (a::·)
  | b::w => afterB w
  | _ => none

/-- **Run one marking pass on the unmarked projection of the tape.**
The first live letter must be $a$. Skip further $a$s until the first $b$, then skip further
$b$s until the first $c$. A wrong live symbol or exhausted input fails the pass. On success
only those three selected letters disappear. Empty input is handled by the acceptance test.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§4.2.3, Stages 1 and 2, pp. 143–145,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This projects the
second-stage transitions onto the letters not yet marked. -/
@[no_expose] def pass : List Letter → Option (List Letter)
  | a::w => afterA w
  | _ => none

private theorem bSpec (w v : List Letter) : afterB w = some v ↔ ∃ j t,
    w = List.replicate j b ++ c::t ∧ v = List.replicate j b ++ t := by
  constructor
  · induction w generalizing v with
    | nil => simp [afterB]
    | cons x w ih =>
      cases x with
      | a => simp [afterB]
      | c => intro h; have : w=v := Option.some.inj h; subst v; exact ⟨0,w,rfl,rfl⟩
      | b => intro h; obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
             obtain ⟨j,t,rfl,rfl⟩ := ih u hu; exact ⟨j+1,t,rfl,rfl⟩
  · rintro ⟨j,t,rfl,rfl⟩; induction j with
    | zero => rfl
    | succ j ih => simp [List.replicate_succ,afterB,ih]

private theorem aSpec (w v : List Letter) : afterA w = some v ↔ ∃ i j t,
    w = List.replicate i a ++ List.replicate (j+1) b ++ c::t ∧
    v = List.replicate i a ++ List.replicate j b ++ t := by
  constructor
  · induction w generalizing v with
    | nil => simp [afterA]
    | cons x w ih =>
      cases x with
      | c => simp [afterA]
      | b => intro h; obtain ⟨j,t,rfl,rfl⟩ := (bSpec w v).mp h; exact ⟨0,j,t,rfl,rfl⟩
      | a => intro h; obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
             obtain ⟨i,j,t,rfl,rfl⟩ := ih u hu; exact ⟨i+1,j,t,rfl,rfl⟩
  · rintro ⟨i,j,t,rfl,rfl⟩; induction i with
    | zero => exact (bSpec ..).2 ⟨j,t,rfl,rfl⟩
    | succ i ih => exact congrArg (Option.map (a::·)) ih

/-- **A successful pass is exactly a reduction on the two initial runs.**
A live word must begin with positive $a$ and $b$ runs immediately followed by a $c$. The
result shortens both runs by one and drops that $c$, without changing the remaining suffix.
This characterization imposes no global order on the suffix.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§4.2.3, Stages 1 and 2, pp. 143–145,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The transition table
supplies the passes; this word-level equivalence is proved here. -/
theorem pass_iff (w v : List Letter) : pass w = some v ↔ ∃ i j t,
    w = List.replicate (i+1) a ++ List.replicate (j+1) b ++ c::t ∧
    v = List.replicate i a ++ List.replicate j b ++ t := by
  cases w with
  | nil => simp [pass,List.replicate_succ]
  | cons x w => cases x <;> simp [pass,aSpec,List.replicate_succ]

/-- **The order check is sufficient on three blocks but cannot be omitted on general input.**
Starting from a word consisting of three ordered runs, repeated successful passes empty
it exactly when the three lengths agree. The input $aabcbc$ also empties under these passes,
and it is not of the form $a^ib^jc^k$, so it is unordered and not in the language. Thus the
initial scan for block order adds a genuine language condition.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§4.2.3, Stages 1 and 2, pp. 143–145,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The text gives the
unordered counterexample. The complete ordered-block criterion below is proved for the
projected pass relation. -/
theorem guarded (i j k : Nat) :
    let R := fun w v => pass w = some v
    (Relation.ReflTransGen R (List.replicate i a ++ List.replicate j b ++ List.replicate k c) [] ↔
      i=j ∧ j=k) ∧ Relation.ReflTransGen R [a,a,b,c,b,c] [] ∧
    ∀ x y z : Nat,
      [a,a,b,c,b,c] ≠ List.replicate x a ++ List.replicate y b ++ List.replicate z c := by
  intro R
  have diff {u v} (p : R u v) (x : Letter) : u.count x = v.count x+1 := by
    obtain ⟨i,j,t,rfl,rfl⟩ := (pass_iff ..).mp p
    cases x <;> simp [List.count_replicate] <;> omega
  constructor
  · constructor
    · intro h
      have inv {u v} (h : Relation.ReflTransGen R u v) :
          u.count a+v.count b=v.count a+u.count b ∧ u.count b+v.count c=v.count b+u.count c := by
        induction h with
        | refl => omega
        | tail _ e ih => have p := diff e a; have q := diff e b; have r := diff e c; omega
      simpa [List.count_replicate] using inv h
    · rintro ⟨rfl,rfl⟩; induction i with
      | zero => exact .refl
      | succ k ih =>
        apply Relation.ReflTransGen.head _ ih
        exact (pass_iff ..).2 ⟨k,k,List.replicate k c,by simp [List.replicate_succ],rfl⟩
  refine ⟨.head (show R [a,a,b,c,b,c] [a,b,c] from rfl) (.single rfl), ?_⟩
  intro x y z h
  have ha : 2 = x := by simpa [List.count_replicate] using congrArg (List.count a) h
  have hb : 2 = y := by simpa [List.count_replicate] using congrArg (List.count b) h
  have hc : 2 = z := by simpa [List.count_replicate] using congrArg (List.count c) h
  subst ha hb hc
  simp [List.replicate] at h

end TripleMark
