/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DiscriminantMinusTwentyThreeMatrixClasses

#print axioms MathlibExt.NumberTheory.discriminant_minus_twenty_three_matrix_classes

-- Orientation reversal: the reflected third representative satisfies the same polynomial and
-- the classification sends it to index `2`, through the determinant `-1` matrix `diag(1, -1)`.
example (i : Fin 3) :
    (∃ P : GL (Fin 2) ℤ, (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) * !![-6,12;-4,7] *
      (P : Matrix (Fin 2) (Fin 2) ℤ) =
        (![!![0,-6;1,1],!![0,-3;2,1],!![-6,-12;4,7]] : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ) i) ↔
      i = 2 := by
  let P : GL (Fin 2) ℤ := ⟨!![1,0;0,-1],!![1,0;0,-1],by decide,by decide⟩
  have hP : (P : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by decide
  have h2 : (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) * !![-6,12;-4,7] *
      (P : Matrix (Fin 2) (Fin 2) ℤ) = !![-6,-12;4,7] := by
    decide
  obtain ⟨j,_,uniq⟩ := MathlibExt.NumberTheory.discriminant_minus_twenty_three_matrix_classes.2
    !![-6,12;-4,7] (by decide)
  have hj : (2 : Fin 3) = j := uniq 2 ⟨P,h2⟩
  constructor
  · intro hi; exact (uniq i hi).trans hj.symm
  · rintro rfl; exact ⟨P,h2⟩
