/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Computability.Language
import Mathlib.Tactic

/-! # Free even-position bits -/

@[expose] public section
namespace OddPositionCode
open scoped Computability

/-- **Interleave fixed ones with the freely chosen bits.**
Write one before each payload bit and optionally append one unmatched final one. The flag
specifies odd total length; in particular the empty payload produces either empty or one.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 2, Exercises 2.1(8) and 2.13(6), pp. 82 and 85,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is the
factorization used here to solve the odd-position exercises. -/
def encode (bs : List Bool) (odd : Bool) :=
  bs.flatMap (fun b => [true,b]) ++ if odd then [true] else []

/-- **Read the free bits and reject malformed fixed positions.**
Consume the word in pairs, expecting one at the start of each pair. Return the payload
and the trailing flag. Positions in the exercise are one-based.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 2, Exercises 2.1(8) and 2.13(6), pp. 82 and 85,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The inverse supplies
unique free-coordinate decoding. -/
def decode : List Bool → Option (List Bool × Bool)
  | [] => some ([],false)
  | [true] => some ([],true)
  | true::b::w => (decode w).map fun (xs,o) => (b::xs,o)
  | false::_ => none

/-- **Three-state odd-position checker.**
State zero expects a fixed one, state one expects a free bit, and state two rejects forever.
Both good states accept at the end since the final one need not have a partner.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 2, Exercises 2.1(8) and 2.13(6), pp. 82 and 85,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The exercise asks for
a deterministic machine; these transitions implement it. -/
def machine : DFA Bool (Fin 3) :=
  ⟨fun q b => if q=2 then 2 else if q=1 then 0 else if b then 1 else 2,
  0,{q | q ≠ 2}⟩

private theorem inv (v : List Bool) (o : Bool) : decode (encode v o) = some (v,o) := by
  induction v with
  | nil => cases o <;> rfl
  | cons b bs ih => change (decode (encode bs o)).map _ = _; rw [ih]; rfl
private theorem sound (w : List Bool) {v o} (h : decode w = some (v, o)) : w = encode v o := by
  cases w with
  | nil => cases h; rfl
  | cons a w => cases a with
    | false => contradiction
    | true => cases w with
      | nil => cases h; rfl
      | cons b w => obtain ⟨⟨z,t⟩,hz,eq⟩ := Option.map_eq_some_iff.mp h
                    cases eq; exact congrArg (fun x => true::b::x) (sound w hz)

private def blocks : Language Bool := {[true,false],[true,true]}
private theorem chunk (xs : List (List Bool)) (h : ∀ x ∈ xs, x ∈ blocks) :
    ∃ v : List Bool, xs.flatten = v.flatMap (fun b => [true,b]) := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨v,e⟩ := ih (fun y hy => h y (by simp [hy]))
    rcases (show x=[true,false] ∨ x=[true,true] from h x (by simp)) with rfl|rfl
    · exact ⟨false::v,by simp [e]⟩
    · exact ⟨true::v,by simp [e]⟩
private theorem dead (w : List Bool) : machine.evalFrom 2 w = 2 := by
  induction w with | nil => rfl | cons b w ih => exact ih
private theorem dfa (w : List Bool) : w ∈ machine.accepts ↔ (decode w).isSome := by
  cases w with
  | nil => exact iff_of_true (by decide : (0:Fin 3) ≠ 2) rfl
  | cons b w => cases b with
    | false => change machine.evalFrom 2 w ≠ 2 ↔ false = true; simp [dead]
    | true => cases w with
      | nil => exact iff_of_true (by decide : (1:Fin 3) ≠ 2) rfl
      | cons b w => change w ∈ machine.accepts ↔ _; simpa [decode] using dfa w

/-- **The regular expression, DFA and unique bit decoder describe the same words.**
The expression repeats either pair 10 or pair 11 and optionally ends with a one. Each
successful decode has exactly one payload and flag, and the word length is twice the
payload length plus the flag. Thus at a fixed length $n$ the free payload has exactly
$\lfloor n/2\rfloor$ bits and the flag is forced by its parity.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 2, Exercises 2.1(8) and 2.13(6), pp. 82 and 85,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source requests
an expression and automaton. The bidirectional code is proved here. -/
theorem characterize (w : List Bool) :
    (w ∈ machine.accepts ↔ w ∈ ({[true,false],[true,true]} : Language Bool)∗ * {[],[true]}) ∧
    (w ∈ machine.accepts ↔ (decode w).isSome) ∧
    ∀ v o, (decode w = some (v,o) ↔ w = encode v o) ∧ (encode v o).length = 2*v.length+o.toNat := by
  refine ⟨?_,dfa w,?_⟩
  · rw [dfa]; constructor
    · intro h; obtain ⟨⟨v,o⟩,hv⟩ := Option.isSome_iff_exists.mp h; rw [sound w hv]
      refine ⟨_,Language.join_mem_kstar (L := v.map (fun b => [true,b])) ?_,
        (if o then [true] else []),?_,?_⟩
      · intro x hx; obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
        cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
      · cases o <;> first | exact Or.inl rfl | exact Or.inr rfl
      · simp [encode,List.flatMap_def]
    · rintro ⟨u,⟨xs,rfl,allowed⟩,z,hz,rfl⟩; obtain ⟨v,e⟩ := chunk xs allowed
      rcases (show z=[] ∨ z=[true] from hz) with rfl|rfl
      · rw [e]; exact Option.isSome_iff_exists.mpr ⟨_,inv v false⟩
      · rw [e]; exact Option.isSome_iff_exists.mpr ⟨_,inv v true⟩
  · intro v o; refine ⟨⟨sound w,fun eq => eq ▸ inv v o⟩,?_⟩
    induction v with
    | nil => cases o <;> rfl
    | cons b v ih => change (true::b::encode v o).length = _; simp [ih]; omega

end OddPositionCode
