/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.CentralSimpleAlgebraDimensionSquare
import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# Tests for square dimension of central simple algebras

The square-dimension theorem gives a square witness for the nontrivial algebra of two-by-two
rational matrices; its dimension forces that witness to be two.

Source: J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter IV, Corollary 2.16
("For a central simple algebra A over k, [A : k] is a square"), p. 131,
https://www.jmilne.org/math/CourseNotes/CFT.pdf.
-/

namespace MathlibExtTest.Algebra.CentralSimpleAlgebraDimensionSquare

example : ∃ n : ℕ, Module.finrank ℚ (Matrix (Fin 2) (Fin 2) ℚ) = n ^ 2 ∧ n = 2 := by
  obtain ⟨n, hn⟩ :=
    MathlibExt.Algebra.CentralSimpleAlgebraDimensionSquareWanted.finrank_centralSimple_eq_sq
      (k := ℚ) (A := Matrix (Fin 2) (Fin 2) ℚ)
  refine ⟨n, hn, ?_⟩
  have hsq : 2 ^ 2 = n ^ 2 := by simpa [Module.finrank_matrix] using hn
  exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hsq.symm

end MathlibExtTest.Algebra.CentralSimpleAlgebraDimensionSquare
