/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingSizeTableSpec
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingPrefixPipeline
import CSLibExt.Computability.CookLevin

/-!
# Interpreting generated ring records as graph variable metadata

The retained framed size word has a unique list of unary sizes. Its position for a compact name
is the ordinal of that variable in the graph list. This gives the exact size and starting offset
needed to turn a clause slot into a graph endpoint.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation

open Function Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Logic.LegacyPL Cslib.Complexity.PolynomialEncoding.OrderedEnumeration
open Machine

/-- The framed unary word table uniquely determines the ordered ring sizes. -/
theorem ringCountsWord_injective : Function.Injective ringCountsWord := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have he : (delimit (cnt true y) ++ ringCountsWord ys).length = 0 := by
        exact (congrArg List.length h).symm
      rw [List.length_append, length_delimit] at he
      omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have he : (delimit (cnt true x) ++ ringCountsWord xs).length = 0 := congrArg List.length h
      rw [List.length_append, length_delimit] at he
      omega
    | cons y ys =>
      have h₁ : undelimit (ringCountsWord (x :: xs)) = some (cnt true x, ringCountsWord xs) :=
        (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mpr rfl
      have h₂ : undelimit (ringCountsWord (y :: ys)) = some (cnt true y, ringCountsWord ys) :=
        (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mpr rfl
      rw [h, h₂] at h₁
      obtain ⟨hxy, htail⟩ := Prod.mk.inj (Option.some.inj h₁)
      have heq : x = y := by
        simpa only [cnt, List.length_replicate] using congrArg List.length hxy.symm
      rw [heq, ih htail.symm]

/-- The numeric list produced by the size scan is precisely the ordered list of graph sizes. -/
theorem ringSizeValues_prepared_eq (φ : CNF) (hw : ∀ c ∈ φ, c.length ≤ 3) :
    ringSizeValues (occurrenceWords (prepareFormula φ)) (occurrenceWords (prepareFormula φ)).dedup =
      (prepareTriangles φ hw).usedVariables.map (prepareTriangles φ hw).ringSize := by
  apply ringCountsWord_injective
  rw [← ringSizeTable_eq_counts, ringSizeTable_prepared_eq φ hw]
  simp only [ringCountsWord, List.flatMap_map]

/-- The dense table index is exactly the graph's variable block index. -/
theorem preparedVariable_numbering_val (φ : CNF) (hw : ∀ c ∈ φ, c.length ≤ 3)
    (i : Fin (occurringVars (prepareFormula φ)).length) :
    ((prepareTriangles φ hw).usedVariableEnumeration.numbering (preparedVariable φ hw i)).val =
      i.val := by
  let T := prepareTriangles φ hw
  let A := T.usedVariableEnumeration
  have hlen : A.entries.length = (occurringVars (prepareFormula φ)).length := by
    change T.usedVariables.length = _
    rw [prepareTriangles_usedVariables, List.length_map, List.length_finRange]
  let j : Fin A.entries.length := ⟨i.val, hlen.symm ▸ i.isLt⟩
  have hj : A.entries.get j = preparedVariable φ hw i := by
    have he : A.entries = (List.finRange (occurringVars (prepareFormula φ)).length).map
        (preparedVariable φ hw) := prepareTriangles_usedVariables φ hw
    have hGet : A.entries[i.val]? = some (preparedVariable φ hw i) := by
      rw [he, List.getElem?_map]
      simp [i.isLt]
    exact Option.some.inj ((List.getElem?_eq_getElem j.isLt).symm.trans hGet)
  have hs := A.numbering_symm_apply j
  rw [hj] at hs
  have ht := congrArg A.numbering hs
  rw [Equiv.apply_symm_apply] at ht
  exact congrArg Fin.val ht.symm

/-- An original name's lookup yields the ring size and vertex-base prefix of its graph variable. -/
theorem preparedVariable_record_eq (φ : CNF) (hw : ∀ c ∈ φ, c.length ≤ 3)
    (i : Fin (occurringVars (prepareFormula φ)).length) :
    let T := prepareTriangles φ hw
    let sizes := ringSizeValues (occurrenceWords (prepareFormula φ))
      (occurrenceWords (prepareFormula φ)).dedup
    sizes[i.val]? = some (T.ringSize (preparedVariable φ hw i)) ∧
      3 * (sizes.take i.val).sum = 3 * T.ringJunctionOffset (preparedVariable φ hw i) := by
  dsimp only
  rw [ringSizeValues_prepared_eq φ hw]
  constructor
  · rw [prepareTriangles_usedVariables, List.map_map, List.getElem?_map]
    simp
  · rw [TriangleFormula.ringJunctionOffset, preparedVariable_numbering_val, ← List.map_take]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation
