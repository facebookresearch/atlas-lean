/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import MathlibExt.Data.Nat.BitEncodingLaws
import Mathlib.Computability.MyhillNerode
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary words of square value

To distinguish the prefixes `1 0^(2j)`, append `1 0^(2i+2) 1`. When `j = i` the
result represents a square. When `j > i` the leading bit still represents a square,
but the two low bits add too little to reach the next square. All these words start
with `1`, so the argument does not depend on which zero-padded words are allowed.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3, Exercise 3(x), p.
23 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The question asks for a nonregularity proof for binary representations of squares. The two
numeral conventions and the separating continuations used for both are given here. -/

@[expose] public section

namespace Language

/-- **Binary strings of square value.** Big-endian bit strings whose natural value is a perfect
square, with `false` = 0 and `true` = 1. Leading zeros are permitted; the empty word has value
zero.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3, Exercise 3(x), p.
23 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks about binary representations of squares. Leading zeroes and an empty
representation of zero are allowed by the positional-value definition chosen here. -/
def binarySquareValues : Language Bool := {w | IsSquare (Nat.ofBitsBE w)}

/-- **Canonical binary numerals of squares.** Canonical big-endian numerals of square natural
numbers: zero is written `[false]`, and every other numeral starts with `true`. The empty word
is not a numeral.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3, Exercise 3(x), p.
23 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks about binary representations of squares. The canonical convention with a
single zero digit for zero and no padding is defined here. -/
def canonicalBinarySquareValues : Language Bool :=
  {w | w ∈ binarySquareValues ∧ (w = [false] ∨ w.head? = some true)}

private def highBit (n : ℕ) : List Bool := true :: List.replicate n false

private def suffix (i : ℕ) : List Bool := highBit (i + i + 2) ++ [true]

private theorem value_highBit (n : ℕ) : Nat.ofBitsBE (highBit n) = 2 ^ n := by
  have hz : Nat.ofBitsBE (List.replicate n false) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, Nat.ofBitsBE_cons, ih]
  simp [highBit, Nat.ofBitsBE_cons, hz]

private theorem value_append_suffix (j i : ℕ) :
    Nat.ofBitsBE (highBit (j + j) ++ suffix i) =
      (2 ^ (j + i + 2)) ^ 2 + 2 * 2 ^ (i + i + 2) + 1 := by
  simp only [suffix, Nat.ofBitsBE_append, value_highBit, List.length_append,
    show Nat.ofBitsBE [true] = 1 from rfl, List.length_cons, List.length_nil]
  simp [highBit, pow_add]
  ring

-- Only the leading-one words are needed to distinguish infinitely many left quotients.
private theorem not_isRegular_of_square_on_leading_one (L : Language Bool)
    (hL : ∀ w, true :: w ∈ L ↔ IsSquare (Nat.ofBitsBE (true :: w))) : ¬ L.IsRegular := by
  intro h
  obtain ⟨i, j, hij, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ ↦ L.leftQuotient (highBit (n + n))) (t := Set.range L.leftQuotient)
    (fun _ ↦ ⟨_, rfl⟩) h.finite_range_leftQuotient
  have hmem (k : ℕ) : suffix i ∈ L.leftQuotient (highBit (k + k)) ↔
      IsSquare ((2 ^ (k + i + 2)) ^ 2 + 2 * 2 ^ (i + i + 2) + 1 : ℕ) := by
    rw [← value_append_suffix, mem_leftQuotient]
    exact hL _
  have hi : suffix i ∈ L.leftQuotient (highBit (i + i)) :=
    (hmem i).2 ⟨2 ^ (i + i + 2) + 1, by ring⟩
  rw [heq] at hi
  obtain ⟨r, hr⟩ := ((hmem j).1 hi).exists_sq
  have hlt : (2 : ℕ) ^ (i + i + 2) < 2 ^ (j + i + 2) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  exact Nat.not_exists_sq' (m := 2 ^ (j + i + 2)) (by omega) (by nlinarith) ⟨r, hr.symm⟩

/-- **Square values in binary are not regular.** The language of big-endian binary strings of
square natural value is not regular, even when leading zeros are allowed and the empty word
denotes zero.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3, Exercise 3(x), p.
23 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a nonregularity proof. The proof here treats arbitrary leading zeroes and
the empty input as representing zero. -/
theorem not_isRegular_binarySquareValues : ¬ binarySquareValues.IsRegular :=
  not_isRegular_of_square_on_leading_one _ fun _ ↦ Iff.rfl

/-- **Canonical square numerals are not regular.** The language of canonical big-endian square
numerals is not regular: zero is written as a single zero bit, and all positive numerals start
with a one bit.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 3, Exercise 3(x), p.
23 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a nonregularity proof. Here it is proved for canonical numerals, with a
one-digit representation of zero and a leading one on positive numerals. -/
theorem not_isRegular_canonicalBinarySquareValues : ¬ canonicalBinarySquareValues.IsRegular :=
  not_isRegular_of_square_on_leading_one _ fun _ ↦ ⟨And.left, fun h ↦ ⟨h, Or.inr rfl⟩⟩

end Language
