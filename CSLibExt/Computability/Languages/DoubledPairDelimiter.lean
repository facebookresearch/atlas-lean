/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # A binary delimiter code for two fields -/

@[expose] public section
namespace DoubledPair

private def twice (w : List Bool) := w.flatMap fun b => [b,b]

/-- **Encode an ordered pair of bit words.**
Duplicate every data bit in each field, inserting the two bits 01 between those fields.
The split occurs on a pair boundary; neither field has to be nonempty.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §1.1.1, pp. 12–13, Representing pairs and tuples,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This implements the displayed binary
representation of pairs. -/
@[no_expose] def encode (u v : List Bool) := twice u ++ false::true::twice v

private def dataOnly : List Bool → Option (List Bool)
  | [] => some []
  | b::c::w => if b=c then (dataOnly w).map (b::·) else none
  | [_] => none

/-- **Parse two-bit cells with exactly one switch between fields.**
Before the switch, equal bits are data and 01 starts the right field. After the switch
only equal pairs are legal. Return none on an incomplete pair, an absent switch, 10, or a
second switch. Consuming a pair at each step fixes the alignment from the start.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §1.1.1, pp. 12–13, Representing pairs and tuples,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This parser verifies the pair framing
supplied in the source. -/
@[no_expose] def decode : List Bool → Option (List Bool × List Bool)
  | b::c::w => if b=c then (decode w).map fun (u,v) => (b::u,v)
               else if b then none else (dataOnly w).map fun v => ([],v)
  | _ => none

private theorem only_inv (w : List Bool) : dataOnly (twice w) = some w := by
  induction w with
  | nil => rfl
  | cons b w ih => change dataOnly (b::b::twice w) = _; simp [dataOnly,ih]
private theorem only_sound (w u : List Bool) (h : dataOnly w = some u) : w = twice u := by
  cases w with
  | nil => cases h; rfl
  | cons b w => cases w with
    | nil => contradiction
    | cons c w => by_cases eq : b=c
                  · subst c; simp only [dataOnly,ite_true,Option.map_eq_some_iff] at h
                    obtain ⟨v,hv,e⟩ := h
                    cases e; exact congrArg (fun z => b::b::z) (only_sound w v hv)
                  · simp [dataOnly,eq] at h
private theorem inv (u v : List Bool) : decode (encode u v) = some (u,v) := by
  induction u with
  | nil => change (dataOnly (twice v)).map _ = _; rw [only_inv]; rfl
  | cons b u ih => change decode (b::b::encode u v) = _; simp [decode,ih]
private theorem sound (w u v : List Bool) (h : decode w = some (u, v)) : w = encode u v := by
  cases w with
  | nil => contradiction
  | cons b w => cases w with
    | nil => contradiction
    | cons c w =>
      by_cases e : b=c
      · subst c
        obtain ⟨x,hw,rfl⟩ : ∃ x, decode w = some (x,v) ∧ b::x = u := by simpa [decode] using h
        exact congrArg (fun z => b::b::z) (sound w x v hw)
      · cases b <;> cases c <;> try contradiction
        obtain ⟨hv,rfl⟩ : dataOnly w = some v ∧ u = [] := by simpa [decode] using h
        exact congrArg (fun z => false::true::z) (only_sound w v hv)

/-- **Successful parsing exactly characterizes the image, with its exact bit length.**
For any proposed pair, a bitstream decodes to it precisely when it is the encoding of that
pair. An encoding uses exactly twice the sum of the two field lengths plus two separator
bits. In particular equality of encodings implies equality of both fields.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §1.1.1, pp. 12–13, Representing pairs and tuples,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This proves uniqueness and the length
count for the example code. -/
theorem specification (w u v : List Bool) : (decode w = some (u,v) ↔ w = encode u v) ∧
    (encode u v).length = 2*(u.length+v.length)+2 := by
  have len (s : List Bool) : (twice s).length = 2*s.length := by
    induction s with
    | nil => rfl
    | cons b s ih => change (b::b::twice s).length = _; simp [ih]; omega
  refine ⟨⟨sound _ _ _,fun e => e ▸ inv _ _⟩,?_⟩; simp [encode,len]; omega

end DoubledPair
