/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostPreparedVariables
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingSizeTable

/-!
# Interpreting each machine ring-size frame in graph order

The machine prints a count for every compact-name word in its original order. This specification
relates the serialized size list to the graph's ordered `usedVariables`, not to an unordered
multiset of counts. The order fixes both running offsets used for printing.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation

open Cslib.Logic.LegacyPL Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program

/-- The table emitted from the canonical raw names contains precisely one size per graph variable
in the correct order. -/
theorem ringSizeTable_prepared_eq (φ : CNF) (hw : ∀ c ∈ φ, c.length ≤ 3) :
    Machine.ringSizeTable (occurrenceWords (prepareFormula φ))
      (occurrenceWords (prepareFormula φ)).dedup =
        ((prepareTriangles φ hw).usedVariables.map fun v =>
          cnt true ((prepareTriangles φ hw).ringSize v)).flatMap delimit := by
  let V := occurringVars (prepareFormula φ)
  let f := Machine.ringSizeFrame (occurrenceWords (prepareFormula φ))
  have hv : (List.finRange V.length).map V.get = V := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp
  have hsize (i : Fin V.length) : f (encodeNat (V.get i)) =
      delimit (cnt true ((prepareTriangles φ hw).ringSize (preparedVariable φ hw i))) := by
    rw [preparedVariable_ringSize]
    rfl
  rw [Machine.ringSizeTable, occurrenceWords_dedup, prepareTriangles_usedVariables]
  change (V.map encodeNat).flatMap f = _
  calc
    (V.map encodeNat).flatMap f = (((List.finRange V.length).map V.get).map encodeNat).flatMap f :=
      congrArg (fun xs => (xs.map encodeNat).flatMap f) hv.symm
    _ = _ := by
      rw [List.flatMap_map, List.flatMap_map, List.flatMap_map, List.flatMap_map]
      apply List.flatMap_congr
      intro i _
      exact hsize i

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation
