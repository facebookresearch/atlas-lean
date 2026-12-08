/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic

/-!
# Substring extraction in SMT-LIB strings

The SMT-LIB alphabet consists of the integers from `0x00000` through `0x2FFFF`.
A word is a list of these code points, not bytes or grapheme clusters.
`substr` and `strAt` are total, including on negative and out-of-range indices.

## Reference

* C. Tinelli, C. Barrett and P. Fontaine, [SMT-LIB Unicode Strings theory][smt-strings],
  SMT-LIB 2.7, revision 2025-12-03, semantics of `str.substr` and `str.at`.

[smt-strings]: https://smt-lib.org/theories-UnicodeStrings.shtml
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.AutomatedReasoning.SMTLIB.UnicodeStrings

/-- An SMT-LIB code point from plane 0, 1 or 2, represented by an integer in
`[0, 0x30000)`. This alphabet is not restricted to Unicode scalar values. -/
abbrev CodePoint := Fin 0x30000

/-- An SMT-LIB string, represented as a list whose length counts code points. -/
abbrev Word := List CodePoint

/-- Total `str.substr`: at a valid zero-based offset, take at most the
requested positive number of code points, clipping at the end of the word.
A negative offset, an offset at or beyond the end, or a nonpositive length
returns the empty word. -/
def substr (w : Word) (offset count : Int) : Word :=
  if 0 ≤ offset ∧ offset < (w.length : Int) ∧ 0 < count then
    (w.drop offset.toNat).take count.toNat
  else []

/-- The length of a substring at a valid offset with a positive request is
the minimum of the request and the number of code points remaining. -/
theorem length_substr_of_bounds (w : Word) {offset count : Int}
    (h₀ : 0 ≤ offset) (hi : offset < (w.length : Int)) (hn : 0 < count) :
    (substr w offset count).length = min count.toNat (w.length - offset.toNat) := by
  rw [substr, ite_eq_left ⟨h₀, hi, hn⟩, List.length_take, List.length_drop]

/-- The output is empty exactly for a negative offset, an offset at or beyond
end of input, or a nonpositive requested length. -/
theorem substr_eq_nil_iff (w : Word) (offset count : Int) :
    substr w offset count = [] ↔ offset < 0 ∨ (w.length : Int) ≤ offset ∨ count ≤ 0 := by
  by_cases h : 0 ≤ offset ∧ offset < (w.length : Int) ∧ 0 < count
  · obtain ⟨h₀, hi, hn⟩ := h
    have hw : offset.toNat < w.length := by omega
    have hp : 0 < count.toNat := by omega
    have hl := length_substr_of_bounds w h₀ hi hn
    constructor
    · intro he
      rw [he, List.length_nil] at hl
      omega
    · omega
  · rw [substr, ite_eq_right h]
    constructor
    · omega
    · intro _
      rfl

/-- At a valid offset with a positive request, the substring is the unique
middle factor preceded by exactly `offset` code points and of length equal
to the clipped request. -/
theorem substr_eq_iff_of_bounds (w v : Word) {offset count : Int}
    (h₀ : 0 ≤ offset) (hi : offset < (w.length : Int)) (hn : 0 < count) :
    substr w offset count = v ↔ ∃ u t : Word,
      w = u ++ v ++ t ∧ u.length = offset.toNat ∧
        v.length = min count.toNat (w.length - offset.toNat) := by
  constructor
  · rintro rfl
    refine ⟨w.take offset.toNat, (w.drop offset.toNat).drop count.toNat, ?_, ?_,
      length_substr_of_bounds w h₀ hi hn⟩
    · rw [substr, ite_eq_left ⟨h₀, hi, hn⟩, List.append_assoc, List.take_append_drop,
        List.take_append_drop]
    · apply List.length_take_of_le
      omega
  · rintro ⟨u, t, he, hu, hv⟩
    have hd : w.drop offset.toNat = v ++ t := by
      rw [he, List.append_assoc]
      exact List.drop_left' hu
    have hl : count.toNat ≤ v.length ∨ v.length + t.length ≤ count.toNat := by
      have hs := congrArg List.length hd
      simp only [List.length_drop, List.length_append] at hs
      omega
    rw [substr, ite_eq_left ⟨h₀, hi, hn⟩, hd]
    rcases hl with h | h
    · have heq : v.length = count.toNat := by omega
      exact List.take_left' heq
    · have ht : t = [] := by
        have hs := congrArg List.length hd
        simp only [List.length_drop, List.length_append] at hs
        have : t.length = 0 := by omega
        simpa only [List.length_eq_zero_iff] using this
      simp only [ht, List.append_nil] at h ⊢
      exact List.take_of_length_le h

/-- Total `str.at`: the one-code-point substring at a zero-based offset, or
empty when that offset is negative or at or beyond the end. -/
def strAt (w : Word) (offset : Int) : Word := substr w offset 1

/-- At a nonnegative offset, `str.at` is the optional indexed code point as
an empty or singleton word. Out-of-range nonnegative indices yield empty. -/
theorem strAt_eq_getElem?_toList (w : Word) {offset : Int} (h₀ : 0 ≤ offset) :
    strAt w offset = w[offset.toNat]?.toList := by
  by_cases hi : offset < (w.length : Int)
  · unfold strAt substr
    rw [ite_eq_left ⟨h₀, hi, by decide⟩]
    change (w.drop offset.toNat).take 1 = _
    rw [List.take_one, List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero]
  · have hw : w.length ≤ offset.toNat := by omega
    rw [strAt, (substr_eq_nil_iff w offset 1).mpr (Or.inr (Or.inl (by omega))),
      List.getElem?_eq_none hw]
    rfl

/-- **SMT-LIB substring extraction.** For a word `w` and integers `i` and `n`: when
`0 ≤ i < w.length` and `n > 0`, `substr w i n` is the middle factor `v` of a factorization
`w = u ++ v ++ t` in which `u` has length `i` and `v` has length `min n (w.length - i)`;
otherwise `substr w i n` is empty. Character extraction `strAt w i` equals `substr w i 1` and is
empty when `i < 0` or `w.length ≤ i`. Lengths count code points.

Source: C. Tinelli, C. Barrett and P. Fontaine,
[SMT-LIB Unicode Strings theory](https://smt-lib.org/theories-UnicodeStrings.shtml),
SMT-LIB 2.7, theory revision 2025-12-03, semantic clauses for `str.substr` and `str.at`. -/
theorem substring_specification (w : Word) (i n : ℤ) :
    ((0 ≤ i ∧ i < (w.length : ℤ) ∧ 0 < n) →
      ∃ u v t : Word, w = u ++ v ++ t ∧
        (u.length : ℤ) = i ∧
        (v.length : ℤ) = min n ((w.length : ℤ) - i) ∧
        substr w i n = v) ∧
    ((i < 0 ∨ (w.length : ℤ) ≤ i ∨ n ≤ 0) → substr w i n = []) ∧
    strAt w i = substr w i 1 ∧
    ((i < 0 ∨ (w.length : ℤ) ≤ i) → strAt w i = []) := by
  refine ⟨?_, (substr_eq_nil_iff w i n).mpr, rfl, ?_⟩
  · rintro ⟨h₀, hi, hn⟩
    obtain ⟨u, t, he, hu, hv⟩ := (substr_eq_iff_of_bounds w (substr w i n) h₀ hi hn).mp rfl
    refine ⟨u, substr w i n, t, he, ?_, ?_, rfl⟩
    · rw [hu]
      exact Int.toNat_of_nonneg h₀
    · have h2 : ((w.length - i.toNat : ℕ) : ℤ) = (w.length : ℤ) - i := by
        rw [Nat.cast_sub (by omega), Int.toNat_of_nonneg h₀]
      rw [hv, Nat.cast_min, h2, Int.toNat_of_nonneg hn.le]
  · intro h
    change substr w i 1 = []
    rcases h with h | h
    · exact (substr_eq_nil_iff w i 1).mpr (Or.inl h)
    · exact (substr_eq_nil_iff w i 1).mpr (Or.inr (Or.inl h))

end Cslib.AutomatedReasoning.SMTLIB.UnicodeStrings
