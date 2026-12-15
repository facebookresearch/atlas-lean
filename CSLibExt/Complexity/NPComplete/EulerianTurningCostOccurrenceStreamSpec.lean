/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostOccurrenceCornerSpec

/-!
# The entire literal stream is the graph corner-label stream

Compare the literal and corner lists at each ordinal. Compactification preserves length and
literal order, so the raw literal's prefix is exactly the prefix before the selected graph
corner. This identifies the complete machine output before grouping the fields into triangles.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation

open Cslib.Logic.LegacyPL Computability
open Machine

/-- Every fragment of the actual traversal corresponds to the corner at the same encounter
position, including duplicate clauses at distinct positions. -/
theorem literalEndpointPieces_eq_cornerWords (φ : CNF) (hw : ∀ c ∈ φ, c.length ≤ 3) :
    let T := prepareTriangles φ hw
    let words := occurrenceWords (prepareFormula φ)
    literalEndpointPieces words.dedup (ringSizeValues words words.dedup) []
      (prepareFormula φ).flatten = T.corners.map T.numberedCornerWord := by
  dsimp only
  let T := prepareTriangles φ hw
  let ψ := prepareFormula φ
  let xs := ψ.flatten
  let raw := occurrenceWords ψ
  let keys := raw.dedup
  let sizes := ringSizeValues raw keys
  have heq : T.corners.map T.cornerData = xs.map (compactLiteral (occurringVars ψ)) :=
    (prepareTriangles_cornerData φ hw).trans (compactFormula_flatten ψ)
  have hLen : T.corners.length = xs.length := by
    simpa only [List.length_map] using congrArg List.length heq
  change literalEndpointPieces keys sizes [] xs = T.corners.map T.numberedCornerWord
  apply List.ext_getElem
  · simp only [literalEndpointPieces_length, List.length_map, hLen]
  · intro j ha hb
    have hj : j < xs.length := by simpa only [literalEndpointPieces_length] using ha
    have hq : j < T.corners.length := hLen.symm ▸ hj
    let q := T.corners[j]
    let lit := xs[j]
    have hlit : lit ∈ ψ.flatten := List.getElem_mem hj
    have hData : T.cornerData q = ((occurringVars ψ).idxOf lit.1, lit.2) := by
      have h := congrArg (fun ys : List (ℕ × Bool) => ys[j]?) heq
      change (T.corners.map T.cornerData)[j]? = (xs.map (compactLiteral (occurringVars ψ)))[j]? at h
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hq,
        List.getElem?_eq_getElem hj, Option.map_some, Option.map_some] at h
      exact Option.some.inj h
    have hIndex : T.corners.idxOf q = j := by
      have hn : T.corners.Nodup := (List.nodup_finRange _).product (List.nodup_finRange _)
      have hm : q ∈ T.corners := List.getElem_mem hq
      have hi := List.idxOf_lt_length_of_mem hm
      exact hn.eq_of_getElem_eq hi hq (List.getElem_idxOf hi)
    have hPref : ((xs.take j).map fun x => encodeNat x.1) = raw.take (T.corners.idxOf q) := by
      change ((ψ.flatten.take j).map fun x => encodeNat x.1) = (occurrenceWords ψ).take _
      rw [hIndex, occurrenceWords_eq, ← List.map_take, ← List.map_take, List.map_map]
      rfl
    rw [literalEndpointPieces_getElem keys [] sizes xs j hj, List.append_nil, hPref,
      List.getElem_map]
    exact preparedLiteralWord_eq_numberedCorner φ hw q lit.1 lit.2
      (mem_occurringVars_of_flatten hlit) hData

/-- The output concatenation equals the ordered graph corner-pair word. -/
theorem labeledStreamWord_eq_cornerWord (φ : CNF) (hw : ∀ c ∈ φ, c.length ≤ 3) :
    let T := prepareTriangles φ hw
    let raw := occurrenceWords (prepareFormula φ)
    labeledStreamWord raw.dedup (ringSizeValues raw raw.dedup) [] (prepareFormula φ).flatten =
      (T.corners.map T.numberedCornerWord).flatten := by
  dsimp only
  rw [labeledStreamWord_eq_flatten, literalEndpointPieces_eq_cornerWords φ hw]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation
