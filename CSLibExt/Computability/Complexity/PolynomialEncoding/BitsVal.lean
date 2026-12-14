/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Encoding
public import Mathlib.Data.Num.Lemmas
import Mathlib.Tactic.Ring

/-!
# Values of little-endian bit strings

`bitsVal` reads a possibly noncanonical little-endian bit string as a natural number, and `canonF`
strips the high zero bits, giving Mathlib's `encodeNat` of the value.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.Fueled

/-- The value of a little-endian bit list, noncanonical lists included.

Source: derived here. -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * bitsVal l

/-- A canonical numeral: empty or ending in a set bit.

Source: derived here. -/
def IsCanon (l : List Bool) : Prop := l = [] ∨ l.getLast? = some true

theorem bitsVal_encodePosNum (p : PosNum) : bitsVal (Computability.encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => simp [Computability.encodePosNum, bitsVal]
  | bit0 p ih => simp [Computability.encodePosNum, bitsVal, ih, PosNum.cast_bit0]; ring
  | bit1 p ih => simp [Computability.encodePosNum, bitsVal, ih, PosNum.cast_bit1]; ring

theorem encodePosNum_ne_nil (p : PosNum) : Computability.encodePosNum p ≠ [] := by
  cases p <;> simp [Computability.encodePosNum]

theorem isCanon_encodePosNum (p : PosNum) : IsCanon (Computability.encodePosNum p) := by
  induction p with
  | one => simp [Computability.encodePosNum, IsCanon]
  | bit0 p ih =>
    right
    rcases ih with h | h
    · exact absurd h (encodePosNum_ne_nil p)
    · simp only [Computability.encodePosNum]
      cases hp : Computability.encodePosNum p with
      | nil => simp [hp] at h
      | cons c t => simpa [hp, List.getLast?_cons_cons] using h
  | bit1 p ih =>
    right
    rcases ih with h | h
    · exact absurd h (encodePosNum_ne_nil p)
    · simp only [Computability.encodePosNum]
      cases hp : Computability.encodePosNum p with
      | nil => simp [hp] at h
      | cons c t => simpa [hp, List.getLast?_cons_cons] using h

theorem bitsVal_encodeNat (n : ℕ) : bitsVal (Computability.encodeNat n) = n := by
  unfold Computability.encodeNat
  rcases h : (n : Num) with _ | p
  · have : n = 0 := by simpa using congrArg (fun x : Num => (x : ℕ)) h
    simp [this, Computability.encodeNum, bitsVal]
  · have h2 := Num.to_of_nat n
    rw [h] at h2
    simp only [Num.cast_pos] at h2
    simp [Computability.encodeNum, bitsVal_encodePosNum, h2]

theorem isCanon_encodeNat (n : ℕ) : IsCanon (Computability.encodeNat n) := by
  unfold Computability.encodeNat
  rcases (n : Num) with _ | p
  · simp [Computability.encodeNum, IsCanon]
  · simpa [Computability.encodeNum] using isCanon_encodePosNum p

theorem bitsVal_pos_of_canon {l : List Bool} (h : IsCanon l) (hl : l ≠ []) : 0 < bitsVal l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons b t ih =>
    cases t with
    | nil =>
      rcases h with h | h
      · simp at h
      · simp only [List.getLast?_singleton, Option.some.injEq] at h
        subst h
        simp [bitsVal]
    | cons c u =>
      have ht : IsCanon (c :: u) := by
        right
        rcases h with h | h
        · simp at h
        · simpa [List.getLast?_cons_cons] using h
      have := ih ht (by simp)
      simp only [bitsVal] at this ⊢
      omega

theorem canon_unique : ∀ {l l' : List Bool}, IsCanon l → IsCanon l' → bitsVal l = bitsVal l' →
    l = l' := by
  intro l
  induction l with
  | nil =>
    intro l' _ h' hv
    cases l' with
    | nil => rfl
    | cons b t =>
      have := bitsVal_pos_of_canon h' (by simp)
      simp only [bitsVal] at hv this; omega
  | cons b t ih =>
    intro l' h h' hv
    cases l' with
    | nil =>
      have := bitsVal_pos_of_canon h (by simp)
      simp only [bitsVal] at hv this; omega
    | cons b' t' =>
      have htc : IsCanon t := by
        cases t with
        | nil => left; rfl
        | cons c u =>
          right
          rcases h with h | h
          · simp at h
          · simpa [List.getLast?_cons_cons] using h
      have htc' : IsCanon t' := by
        cases t' with
        | nil => left; rfl
        | cons c u =>
          right
          rcases h' with h | h
          · simp at h
          · simpa [List.getLast?_cons_cons] using h
      simp only [bitsVal] at hv
      have e1 : b = b' := by cases b <;> cases b' <;> simp at hv ⊢ <;> omega
      subst e1
      have e2 : bitsVal t = bitsVal t' := by omega
      rw [ih htc htc' e2]

/-- Strip the high zero bits.

Source: derived here. -/
def canonF : List Bool → List Bool
  | [] => []
  | b :: l => if canonF l = [] then (if b then [true] else []) else b :: canonF l

theorem isCanon_canonF : ∀ l, IsCanon (canonF l) := by
  intro l
  induction l with
  | nil => left; rfl
  | cons b l ih =>
    simp only [canonF]
    by_cases h : canonF l = []
    · cases b <;> simp [h, IsCanon]
    · right
      rcases ih with h' | h'
      · exact absurd h' h
      · simp only [h, ↓reduceIte]
        cases hc : canonF l with
        | nil => exact absurd hc h
        | cons c t => simpa [hc, List.getLast?_cons_cons] using h'

theorem bitsVal_canonF : ∀ l, bitsVal (canonF l) = bitsVal l := by
  intro l
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [canonF]
    by_cases h : canonF l = []
    · simp only [h, ↓reduceIte]
      have : bitsVal l = 0 := by rw [← ih, h]; rfl
      cases b <;> simp [bitsVal, this]
    · simp only [h, ↓reduceIte]
      simp [bitsVal, ih]

theorem canonF_eq (l : List Bool) : canonF l = Computability.encodeNat (bitsVal l) :=
  canon_unique (isCanon_canonF l) (isCanon_encodeNat _) (by rw [bitsVal_canonF, bitsVal_encodeNat])

end Cslib.Complexity.PolynomialEncoding.Fueled
