/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostOccurrenceStreamPieces
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingRecordSpec
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostOccurrenceRank

/-!
# Matching a raw literal fragment to the numbered graph corner

The input's raw name selects the record for its exact compact variable. Counting in the reverse
encountered list gives the same local rank as counting in the forward prefix. The two arithmetic
addresses then match the numbered graph's incoming and outgoing corner ports.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation

open Cslib.Logic.LegacyPL Computability
open Cslib.Complexity.PolynomialEncoding.StackWords
open Machine

/-- The incoming and outgoing port labels of one corner, in the machine's internal format. -/
def TriangleFormula.numberedCornerWord {n : ℕ} (φ : TriangleFormula n) (q : φ.Corner) : List Bool :=
  terminalPairWord (φ.reductionVertices.numbering (.inl (φ.cornerPort q 0))).val
    (φ.reductionVertices.numbering (.inl (φ.cornerPort q 1))).val

private theorem numWordMatches_reverse (q : List Bool) (ws : List (List Bool)) :
    numWordMatches q ws.reverse = numWordMatches q ws := by
  simp only [numWordMatches, List.filter_reverse, List.length_reverse]

/-- The occurrence fragment computed with the raw name and reverse prefix is exactly the
numbered pair for this graph corner. -/
theorem preparedLiteralWord_eq_numberedCorner (φ : CNF) (hw : ∀ c ∈ φ, c.length ≤ 3)
    (q : (prepareTriangles φ hw).Corner) (a : ℕ) (p : Bool)
    (ha : a ∈ occurringVars (prepareFormula φ))
    (hData : (prepareTriangles φ hw).cornerData q =
      ((occurringVars (prepareFormula φ)).idxOf a, p)) :
    let T := prepareTriangles φ hw
    let words := occurrenceWords (prepareFormula φ)
    labeledLiteralWord words.dedup (words.take (T.corners.idxOf q)).reverse
      (ringSizeValues words words.dedup) (a, p) = T.numberedCornerWord q := by
  dsimp only
  let T := prepareTriangles φ hw
  let raw := prepareFormula φ
  let keys := (occurrenceWords raw).dedup
  let sizes := ringSizeValues (occurrenceWords raw) keys
  let i : Fin (occurringVars raw).length :=
    ⟨(occurringVars raw).idxOf a, List.idxOf_lt_length_of_mem ha⟩
  let v := T.variableOf q
  have hv : preparedVariable φ hw i = v := by
    apply Subtype.ext
    apply Fin.ext
    exact (congrArg Prod.fst hData).symm
  have hp : (T.literalAt q).2 = p := congrArg Prod.snd hData
  have hm := preparedVariable_record_eq φ hw i
  change sizes[i.val]? = some (T.ringSize (preparedVariable φ hw i)) ∧
    3 * (sizes.take i.val).sum = 3 * T.ringJunctionOffset (preparedVariable φ hw i) at hm
  rw [hv] at hm
  have hKey : keys.idxOf (encodeNat a) = i.val := idxOf_compactName_word raw a
  have hRank := preparedOccurrenceIndex_eq_raw_prefix φ hw q a ha (congrArg Prod.fst hData)
  change labeledLiteralWord keys ((occurrenceWords raw).take (T.corners.idxOf q)).reverse
    sizes (a, p) = T.numberedCornerWord q
  unfold labeledLiteralWord TriangleFormula.numberedCornerWord
  change occurrenceWord (3 * (sizes.take (keys.idxOf (encodeNat a))).sum)
    (sizes[keys.idxOf (encodeNat a)]?.getD 0)
    (numWordMatches (encodeNat a) ((occurrenceWords raw).take (T.corners.idxOf q)).reverse) p = _
  rw [hKey, hm.1, hm.2, Option.getD_some, numWordMatches_reverse, ← hRank,
    T.cornerPort_numbering q 0, T.cornerPort_numbering q 1]
  change occurrenceWord (3 * T.ringJunctionOffset v) (T.ringSize v) (T.occurrenceIndex q).val p = _
  simp only [occurrenceWord, hp, clauseSlot_first_even, clauseSlot_second_even, v]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation
