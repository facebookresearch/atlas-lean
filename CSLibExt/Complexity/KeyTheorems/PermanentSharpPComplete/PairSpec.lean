/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.GridStages
public import CSLibExt.Computability.Complexity.Host
public import Mathlib.Tactic.DeriveFintype

/-!
# The pair stage of the grid-matrix emitter: specification

`readU` reads one unary block (ones up to the first zero), `parseItems` reads a whole bit list as
items of four unary blocks, with the descriptor clamped at a bound `D`. The pair machine computes
`pairStage f (parseItems D x)` on every bit list `x`; on the bits of a list of items whose
descriptors are at most `D` this is `pairStage f` of that list (`parseItems_itemsBits`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid

/-- **Value of a unary block:** the number of leading ones. -/
def uval : List Bool → ℕ
  | true :: l => uval l + 1
  | _ => 0

/-- **Rest after a unary block:** the list after the leading ones and the zero that ends them. -/
def urest : List Bool → List Bool
  | true :: l => urest l
  | false :: l => l
  | [] => []

/-- **The consumed prefix of a unary block.** The leading ones of a list of booleans followed by
the zero that ends them, or all of the list if it contains no zero. -/
def upre : List Bool → List Bool
  | true :: l => true :: upre l
  | false :: _ => [false]
  | [] => []

theorem upre_append_urest (l : List Bool) : upre l ++ urest l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [upre, urest, ih]

theorem length_urest_le (l : List Bool) : (urest l).length ≤ l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b <;> simp [urest]
    omega

theorem length_urest_lt {l : List Bool} (h : l ≠ []) : (urest l).length < l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons b l =>
    have := length_urest_le l
    cases b <;> simp [urest]
    omega

theorem uval_add_length_urest (l : List Bool) : uval l + (urest l).length ≤ l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b <;> simp [uval, urest]
    omega

/-- **Reading items with fuel.** With fuel $0$ or on the empty list, no items. Otherwise the item
of the first four unary blocks of the list (the first value clamped at $D$), followed by the
items read from the rest of the list with one less fuel. -/
def parseAux (D : ℕ) : ℕ → List Bool → List (ℕ × ℕ × ℕ × ℕ)
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, l@(_ :: _) =>
    let l₁ := urest l
    let l₂ := urest l₁
    let l₃ := urest l₂
    (min (uval l) D, uval l₁, uval l₂, uval l₃) :: parseAux D n (urest l₃)

/-- **Reading a bit list as items** of four unary blocks, the first clamped at `D`. -/
def parseItems (D : ℕ) (l : List Bool) : List (ℕ × ℕ × ℕ × ℕ) := parseAux D l.length l

/-- **The rest after one item.** The list left after removing four unary blocks from the
front. -/
def irest (l : List Bool) : List Bool := urest (urest (urest (urest l)))

theorem length_irest_lt {l : List Bool} (h : l ≠ []) : (irest l).length < l.length :=
  lt_of_le_of_lt ((length_urest_le _).trans ((length_urest_le _).trans (length_urest_le _)))
    (length_urest_lt h)

theorem parseAux_eq (D : ℕ) : ∀ (n : ℕ) (l : List Bool), l.length ≤ n →
    parseAux D n l = parseItems D l := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl
    cases l with
    | nil => cases n <;> simp [parseAux, parseItems]
    | cons b l' =>
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hl; omega⟩
      have h1 : (urest (urest (urest (urest (b :: l'))))).length < l'.length + 1 := by
        simpa [irest] using length_irest_lt (l := b :: l') (by simp)
      have hl' : l'.length ≤ n := by simpa using hl
      simp only [parseItems, List.length_cons, parseAux]
      congr 1
      rw [ih n (by omega) _ (by omega), ih l'.length (by omega) _ (by omega)]

theorem parseItems_cons {D : ℕ} {l : List Bool} (h : l ≠ []) :
    parseItems D l = (min (uval l) D, uval (urest l), uval (urest (urest l)),
      uval (urest (urest (urest l)))) :: parseItems D (irest l) := by
  cases l with
  | nil => exact absurd rfl h
  | cons b l' =>
    have h1 := length_irest_lt (l := b :: l') (by simp)
    simp only [parseItems, List.length_cons, parseAux]
    congr 1
    exact parseAux_eq D _ _ (by unfold irest at h1; simpa using Nat.le_of_lt_succ h1)

@[simp] theorem parseItems_nil (D : ℕ) : parseItems D [] = [] := rfl

theorem uval_unary_append (n : ℕ) (l : List Bool) : uval (unary n ++ l) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [unary, List.replicate_succ, uval] using ih

theorem urest_unary_append (n : ℕ) (l : List Bool) : urest (unary n ++ l) = l := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [unary, List.replicate_succ, urest] using ih

theorem parseItems_itemsBits (D : ℕ) (xs : List (ℕ × ℕ × ℕ × ℕ)) (h : ∀ x ∈ xs, x.1 ≤ D) :
    parseItems D (itemsBits xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨d, a, b, c⟩ := x
    have hne : itemsBits ((d, a, b, c) :: xs) ≠ [] := by
      simp [itemsBits, itemBits, unary]
    rw [parseItems_cons hne]
    simp only [itemsBits, List.flatMap_cons, itemBits, List.append_assoc, uval_unary_append,
      urest_unary_append, irest]
    have hd : d ≤ D := h (d, a, b, c) (by simp)
    rw [Nat.min_eq_left hd, ← itemsBits, ih (fun x hx => h x (by simp [hx]))]

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid
