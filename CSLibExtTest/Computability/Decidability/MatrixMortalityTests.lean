/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.MatrixMortality
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Group.Subsemigroup.Basic

/-!
# Tests for matrix mortality

Check the empty set, zero and identity singletons, and a nonzero square-zero generator
that has to be used twice. Check that the fixed-size restriction counts distinct matrices.
-/

open Cslib.Decidability
open scoped Matrix

private abbrev IntMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℤ

example : ¬MatrixMortal (∅ : Finset (IntMatrix 1)) := by
  simpa [matrixMortal_iff_zero_mem_closure] using
    (Subsemigroup.notMem_bot (x := (0 : IntMatrix 1)))

example : MatrixMortal ({0} : Finset (IntMatrix 2)) :=
  (matrixMortal_iff_zero_mem_closure _).2 (Subsemigroup.subset_closure (by simp))

example : ¬MatrixMortal ({1} : Finset (IntMatrix 1)) := by
  rw [matrixMortal_one_iff]
  decide

private def N : IntMatrix 2 := !![0, 1; 0, 0]

example : N ≠ 0 := by decide

private theorem nilpotent_square : N * N = 0 := by decide

example : MatrixMortalityAt 1 ({N} : Finset (IntMatrix 2)) := by
  apply (matrixMortalityAt_iff_card_and_zero_mem_closure _ _).2
  refine ⟨Finset.card_singleton _, ?_⟩
  have hm : N ∈ Subsemigroup.closure ({N} : Set (IntMatrix 2)) :=
    Subsemigroup.subset_closure (Set.mem_singleton _)
  simpa only [Finset.coe_singleton, nilpotent_square] using mul_mem hm hm

example : ¬MatrixMortalityAt 2 ({N} : Finset (IntMatrix 2)) := by
  rw [matrixMortalityAt_iff_card_and_zero_mem_closure]
  simp
