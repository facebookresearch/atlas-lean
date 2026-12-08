/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Text

Strings are lists of Unicode scalar values (`Char`). RFC 6350 §3.1 fixes UTF-8 as the
charset; a Lean `Char` is a scalar value, so every list of them has a UTF-8 encoding and
`NON-ASCII` (UTF8-2 / UTF8-3 / UTF8-4) is "code point at least U+0080".
-/

namespace Rfc6350

/-- A string: a list of Unicode scalar values. -/
abbrev Str := List Char

/-- `ALPHA`. -/
def isAlpha (c : Char) : Bool := ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')
/-- `DIGIT`. -/
def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- The longest prefix whose characters satisfy `p`, and the rest. -/
def spanP (p : Char → Bool) : Str → Str × Str
  | [] => ([], [])
  | c :: cs =>
    if p c then
      let r := spanP p cs
      (c :: r.1, r.2)
    else ([], c :: cs)

theorem spanP_append_of {p : Char → Bool} (xs ys : Str) (h : ∀ x ∈ xs, p x = true) :
    spanP p (xs ++ ys) = (xs ++ (spanP p ys).1, (spanP p ys).2) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : p x = true := h x (List.mem_cons_self ..)
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp [spanP, hx, ih']

theorem spanP_of_not {p : Char → Bool} (y : Char) (ys : Str) (h : p y = false) :
    spanP p (y :: ys) = ([], y :: ys) := by
  simp [spanP, h]

theorem spanP_all {p : Char → Bool} (xs : Str) (h : ∀ x ∈ xs, p x = true) :
    spanP p xs = (xs, []) := by
  have := spanP_append_of (p := p) xs [] h
  simpa [spanP] using this

theorem spanP_split {p : Char → Bool} (xs : Str) (y : Char) (ys : Str)
    (h : ∀ x ∈ xs, p x = true) (hy : p y = false) :
    spanP p (xs ++ y :: ys) = (xs, y :: ys) := by
  rw [spanP_append_of xs _ h, spanP_of_not y ys hy]
  simp

theorem char_beq_self (x : Char) : (x == x) = true := decide_eq_true rfl

/-- `l == l` for character lists, without the classical `LawfulBEq` instance. -/
theorem str_beq_self (l : Str) : (l == l) = true := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show (x == x && (xs == xs)) = true
    rw [char_beq_self, ih]; rfl

end Rfc6350
