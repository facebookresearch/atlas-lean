/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostVariables
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackCountMatches
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Grouping names by comparing their canonical raw words

The grouping machine works with raw little-endian variable words. Equality, retaining the last
occurrence, looking up the dense index, and counting occurrences all commute with this faithful
encoding. Thus the loops need only word operations, not unary representations of the potentially
large original name values.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation

open Computability MetaMathlibExt.BitstringEncoding Cslib.Logic.LegacyPL
open Cslib.Complexity.PolynomialEncoding.StackWords

/-- Binary variable words are an injective representation of the input labels. -/
theorem canonicalNameWord_injective : Function.Injective encodeNat := by
  intro a b h
  have eq : bitEncode a = bitEncode b := h
  have hh := congrArg (bitDecode (α := ℕ)) eq
  simpa only [bitDecode_bitEncode, Option.some.injEq] using hh

/-- The occurrence word list, without duplicate elimination. -/
def occurrenceWords (φ : CNF) : List (List Bool) :=
  (φ.flatMap fun c => c.map Prod.fst).map encodeNat

/-- Keeping the last occurrence of each raw word gives exactly the repository's chosen compact
name order, with no reordering of distinct names. -/
theorem occurrenceWords_dedup (φ : CNF) : (occurrenceWords φ).dedup =
    (occurringVars φ).map encodeNat :=
  List.dedup_map_of_injective canonicalNameWord_injective _

/-- The first word match is at the same position as the first numeric match in the unencoded
specification. The no-match case also agrees, returning the list length. -/
theorem idxOf_encodeNat_map (xs : List ℕ) (a : ℕ) :
    (xs.map encodeNat).idxOf (encodeNat a) = xs.idxOf a := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have he : encodeNat b = encodeNat a ↔ b = a := canonicalNameWord_injective.eq_iff
    simp [List.idxOf_cons, he, ih]

/-- A framed lookup of an occurring variable gives its exact dense label. -/
theorem idxOf_compactName_word (φ : CNF) (n : ℕ) :
    ((occurrenceWords φ).dedup).idxOf (encodeNat n) =
      (occurringVars φ).idxOf n := by
  rw [occurrenceWords_dedup, idxOf_encodeNat_map]

/-- Counting canonical word matches gives the same count as counting the original names. -/
theorem numWordMatches_encodeNat (xs : List ℕ) (n : ℕ) :
    numWordMatches (encodeNat n) (xs.map encodeNat) =
      (xs.filter fun m => decide (m = n)).length := by
  unfold numWordMatches
  rw [List.filter_map, List.length_map]
  have h : ((fun w ↦ decide (w = encodeNat n)) ∘ encodeNat) = fun m ↦ decide (m = n) := by
    funext m
    by_cases hm : m = n
    · simp [hm]
    · have hw : encodeNat m ≠ encodeNat n := fun he => hm (canonicalNameWord_injective he)
      simp [hw, hm]
  rw [h]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation
