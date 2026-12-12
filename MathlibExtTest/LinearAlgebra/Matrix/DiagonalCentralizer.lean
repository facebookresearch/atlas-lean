/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.DiagonalCentralizer

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.DiagonalCentralizer

-- The centralizer as a set is the range of the diagonal-matrix construction.
example {K n : Type*} [Field K] [Fintype n] [DecidableEq n] (d : n → K)
    (hd : Function.Injective d) :
    {B : Matrix n n K | Commute (diagonal d) B} = Set.range (diagonal : (n → K) → Matrix n n K) := by
  ext B
  change Commute (diagonal d) B ↔ _
  rw [commute_diagonal_left_iff_of_injective d hd B]
  exact ⟨fun h ↦ ⟨B.diag, h.diagonal_diag⟩, fun ⟨e, he⟩ ↦ he ▸ isDiag_diagonal e⟩

-- No subtraction or division is needed to force an off-diagonal entry to vanish.
example (B : Matrix (Fin 3) (Fin 3) ℕ) (h : Commute (diagonal Fin.val) B) : B 0 2 = 0 :=
  (commute_diagonal_left_iff_of_injective Fin.val Fin.val_injective B).mp h (by decide)

end MathlibExtTest.LinearAlgebra.Matrix.DiagonalCentralizer
