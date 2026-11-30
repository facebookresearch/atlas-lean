/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice above covers ATLAS integration changes.
Original upstream code retains its original license notices below.
-/

/-
Imported from formal-math with the original source and Apache-2.0 notice retained below.
The ATLAS integration adds this header; see OpenConjectures/SOURCES.md.
-/

/-
Copyright (c) 2026 Codex Rowan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex Rowan
-/
module

public import OpenConjectures.GraphTheory.BookRamseyNumbers.Statement

/-! # ASCII encoding of Book Ramsey adjacency bits -/

@[expose] public section

namespace BookRamseyNumbers

/-- Full ASCII scalar codes, with zero bits represented by `0`. -/
def bitCode (bit : Bool) : ℕ := bif bit then 49 else 48

/-- The corresponding ASCII character. -/
def bitCharacter (bit : Bool) : Char := bif bit then '1' else '0'

/-- Render every bit in order, retaining leading zero characters. -/
def encodeBits (bits : List Bool) : String :=
  String.ofList (bits.map bitCharacter)

/-- Scalar codes of the rendered adjacency string. -/
def bitCodes (bits : List Bool) : List ℕ := bits.map bitCode

/-- A total decoding map that agrees with bit decoding on the binary alphabet. -/
def bitOfCode (code : ℕ) : Bool := decide (code = 49)

/-- Decode scalar codes, treating every value except ASCII one as a zero bit. -/
def bitsOfCodes (codes : List ℕ) : List Bool := codes.map bitOfCode

/-- Every scalar is an ASCII zero or one. -/
def validBinaryCodes (codes : List ℕ) : Prop :=
  ∀ code ∈ codes, code = 48 ∨ code = 49

/-- Strict decoding rejects a character outside the full ASCII binary alphabet. -/
def decodeBits (text : String) : Option (List Bool) :=
  let codes := text.toList.map Char.toNat
  if codes.all (fun code => decide (code = 48 ∨ code = 49)) then
    some (bitsOfCodes codes)
  else none

@[simp]
theorem bitCharacter_toNat (bit : Bool) : (bitCharacter bit).toNat = bitCode bit := by
  cases bit <;> rfl

@[simp]
theorem bitOfCode_bitCode (bit : Bool) : bitOfCode (bitCode bit) = bit := by
  cases bit <;> rfl

@[simp]
theorem encodeBits_scalarCodes (bits : List Bool) :
    (encodeBits bits).toList.map Char.toNat = bitCodes bits := by
  simp [encodeBits, bitCodes, List.map_map]

@[simp]
theorem encodeBits_length (bits : List Bool) : (encodeBits bits).length = bits.length := by
  simp [encodeBits]

@[simp]
theorem bitsOfCodes_bitCodes (bits : List Bool) : bitsOfCodes (bitCodes bits) = bits := by
  unfold bitsOfCodes bitCodes
  rw [List.map_map]
  calc
    bits.map (fun bit => bitOfCode (bitCode bit)) = bits.map id := by
      apply List.map_congr_left
      intro bit _
      exact bitOfCode_bitCode bit
    _ = bits := List.map_id bits

theorem validBinaryCodes_bitCodes (bits : List Bool) : validBinaryCodes (bitCodes bits) := by
  intro code member
  obtain ⟨bit, _, rfl⟩ := List.mem_map.mp member
  cases bit <;> simp [bitCode]

theorem bitCodes_bitsOfCodes {codes : List ℕ} (valid : validBinaryCodes codes) :
    bitCodes (bitsOfCodes codes) = codes := by
  unfold bitCodes bitsOfCodes
  rw [List.map_map]
  calc
    codes.map (fun code => bitCode (bitOfCode code)) = codes.map id := by
      apply List.map_congr_left
      intro code member
      rcases valid code member with zero | one
      · subst code
        rfl
      · subst code
        rfl
    _ = codes := List.map_id codes

@[simp]
theorem decodeBits_encodeBits (bits : List Bool) : decodeBits (encodeBits bits) = some bits := by
  have valid : (bitCodes bits).all (fun code => decide (code = 48 ∨ code = 49)) = true := by
    simpa only [validBinaryCodes, List.all_eq_true, decide_eq_true_eq]
      using validBinaryCodes_bitCodes bits
  simp only [decodeBits, encodeBits_scalarCodes, valid, ↓reduceIte, bitsOfCodes_bitCodes]

theorem encodeBits_decodeBits {text : String} {bits : List Bool}
    (decoded : decodeBits text = some bits) : encodeBits bits = text := by
  dsimp only [decodeBits] at decoded
  split at decoded
  · rename_i alphabet
    have recovered : bitsOfCodes (text.toList.map Char.toNat) = bits :=
      Option.some.inj decoded
    have valid : validBinaryCodes (text.toList.map Char.toNat) := by
      simpa only [validBinaryCodes, List.all_eq_true, decide_eq_true_eq] using alphabet
    have scalars : (encodeBits bits).toList.map Char.toNat = text.toList.map Char.toNat := by
      rw [encodeBits_scalarCodes, ← recovered]
      exact bitCodes_bitsOfCodes valid
    apply String.toList_injective
    exact (List.map_injective_iff.mpr fun a b equal => Char.toNat_inj.mp equal) scalars
  · cases decoded

theorem bitCode_primrec : Primrec bitCode :=
  Primrec.cond Primrec.id (Primrec.const 49) (Primrec.const 48)

theorem bitOfCode_primrec : Primrec bitOfCode :=
  Primrec₂.comp (PrimrecRel.decide Primrec.eq) Primrec.id (Primrec.const 49)

theorem bitCodes_primrec : Primrec bitCodes := by
  have element : Primrec₂ fun (_ : List Bool) (bit : Bool) => bitCode bit :=
    (bitCode_primrec.comp Primrec.snd).to₂
  exact Primrec.list_map Primrec.id element

theorem bitsOfCodes_primrec : Primrec bitsOfCodes := by
  have element : Primrec₂ fun (_ : List ℕ) (code : ℕ) => bitOfCode code :=
    (bitOfCode_primrec.comp Primrec.snd).to₂
  exact Primrec.list_map Primrec.id element

/-- Computability of one bit family transfers to its exact rendered scalar codes. -/
theorem computable_encodeBits_scalarCodes {solution : ℕ → List Bool}
    (computed : Computable solution) :
    Computable fun n => (encodeBits (solution n)).toList.map Char.toNat := by
  apply Computable.of_eq (bitCodes_primrec.to_comp.comp computed)
  intro n
  exact (encodeBits_scalarCodes (solution n)).symm

/-- The scalar-coded output has the source alphabet and the same labelled graph. -/
def validCodeOutput (n : ℕ) (codes : List ℕ) : Prop :=
  validBinaryCodes codes ∧ validOutput n (bitsOfCodes codes)

theorem validCodeOutput_iff (n : ℕ) (codes : List ℕ) :
    validCodeOutput n codes ↔
      ∃ bits : List Bool, codes = bitCodes bits ∧ validOutput n bits := by
  constructor
  · rintro ⟨alphabet, valid⟩
    exact ⟨bitsOfCodes codes, (bitCodes_bitsOfCodes alphabet).symm, valid⟩
  · rintro ⟨bits, rfl, valid⟩
    exact ⟨validBinaryCodes_bitCodes bits, by simpa only [bitsOfCodes_bitCodes] using valid⟩

/-- One computable scalar-code family satisfies the source's adjacency conditions. -/
def encodedConjecture : Prop :=
  ∃ solution : ℕ → List ℕ,
    Computable solution ∧ ∀ n : ℕ, 1 ≤ n → validCodeOutput n (solution n)

theorem encodedConjecture_iff : encodedConjecture ↔ conjecture := by
  constructor
  · rintro ⟨solution, computed, valid⟩
    refine ⟨fun n => bitsOfCodes (solution n), bitsOfCodes_primrec.to_comp.comp computed, ?_⟩
    intro n positive
    exact (valid n positive).2
  · rintro ⟨solution, computed, valid⟩
    refine ⟨fun n => bitCodes (solution n), bitCodes_primrec.to_comp.comp computed, ?_⟩
    intro n positive
    exact ⟨validBinaryCodes_bitCodes (solution n),
      by simpa only [bitsOfCodes_bitCodes] using valid n positive⟩

end BookRamseyNumbers
