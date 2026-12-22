/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.RectangularPermanentMinors
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Fin.Basic

open Matrix Finset Set.powersetCard

namespace RectangularPermanentMinorsTest

-- Unit rows in the first genuinely rectangular, nonsingleton case give 4/3, not 1.
example (A : Matrix (Fin 2) (Fin 3) ℂ) (hA : ∀ i, ∑ j, ‖A i j‖ ^ 2 = 1) :
    (∑ J : Set.powersetCard (Fin 3) 2, ‖(A.submatrix id (ofFinEmbEquiv.symm J)).permanent‖ ^ 2) ≤
      4 / 3 := by
  have h := (rectangular_permanent_minor_bound (by decide : 0 < 2) (by decide : 2 ≤ 3)).1 A
  norm_num [hA, Nat.choose, Nat.factorial] at h ⊢
  exact h

-- Check the equality witness numerically: three maximal minors, each with permanent two.
example :
    let O : Matrix (Fin 2) (Fin 3) ℂ := of fun _ _ ↦ 1
    (∑ J : Set.powersetCard (Fin 3) 2, ‖(O.submatrix id (ofFinEmbEquiv.symm J)).permanent‖ ^ 2) =
      12 := by
  intro O
  have h := (rectangular_permanent_minor_bound (by decide : 0 < 2) (by decide : 2 ≤ 3)).2
  calc _ = _ := h
       _ = 12 := by norm_num [O, Nat.choose, Nat.factorial]

-- In a nonconstant complex example only one of the three maximal permanents survives;
-- deleting column 2 gives 2i, whereas deleting column 0 or 1 gives exact phase cancellation.
example :
    let A : Matrix (Fin 2) (Fin 3) ℂ := !![1, 1, 1; Complex.I, Complex.I, -Complex.I]
    ∀ d : Fin 3, (A.submatrix id (Fin.succAboveOrderEmb d)).permanent =
      if d = 2 then 2 * Complex.I else 0 := by
  intro A d
  have hn : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have h' := congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h
    norm_num at h'
  have hu : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    symm
    apply eq_univ_of_card
    simp [hn, Fintype.card_perm]
  rw [permanent, hu]
  fin_cases d <;> norm_num [Fin.prod_univ_two, hn, A, submatrix_apply, Fin.succAboveOrderEmb,
    Fin.succAbove, two_mul]

end RectangularPermanentMinorsTest
