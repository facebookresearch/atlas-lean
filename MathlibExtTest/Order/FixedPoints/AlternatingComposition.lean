/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.FixedPoints.AlternatingComposition

open OrderHom

private def firstMap : Prop × Prop →o Prop := ⟨Prod.fst, fun _ _ h => h.1⟩
private def diagonalMap : Prop →o Prop × Prop := ⟨fun p => (p, p), fun _ _ h => ⟨h, h⟩⟩

-- Projecting the diagonal and reinstating the other coordinate are inverse on fixed points.
example (p : Prop) :
    ((fixedPointsAlternatingIso firstMap diagonalMap).symm ⟨p, rfl⟩ : Prop × Prop) = (p, p) := rfl

private theorem rising : (True, False) ≤ (diagonalMap.comp firstMap) (True, False) :=
  ⟨id, False.elim⟩

private theorem falling : (diagonalMap.comp firstMap) (False, True) ≤ (False, True) :=
  ⟨id, fun _ => trivial⟩

-- Neither seed is itself fixed. The extremal fixed points transport to opposite values.
example : firstMap ((diagonalMap.comp firstMap).nextFixed (True, False) rising) = True := by
  rw [map_nextFixed_alternating]
  exact le_antisymm (fun _ => trivial)
    ((firstMap.comp diagonalMap).le_nextFixed (firstMap.mono rising))

example : firstMap ((diagonalMap.comp firstMap).prevFixed (False, True) falling) = False := by
  rw [map_prevFixed_alternating]
  exact le_antisymm ((firstMap.comp diagonalMap).prevFixed_le (firstMap.mono falling)) False.elim
