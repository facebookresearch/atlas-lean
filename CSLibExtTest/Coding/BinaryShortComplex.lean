/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Coding.BinaryShortComplex

/-! A nonzero boundary on each side leaves one middle coordinate free. Transposing exchanges
the boundary maps; the ordinary Hamming weight counts coordinates before quotienting. -/

open Cslib.CodingTheory Module Matrix

private def first : Fin 3 → ZMod 2 := fun i => if i = 0 then 1 else 0
private def last : Fin 3 → ZMod 2 := fun i => if i = 2 then 1 else 0

private def disjointBoundaries : BinaryShortComplex 3 3 3 where
  d₂ := diagonal first
  d₁ := diagonal last
  comp_zero := by
    rw [diagonal_mul_diagonal]
    apply diagonal_eq_zero.mpr
    decide

example : finrank (ZMod 2) disjointBoundaries.Homology = 1 := by
  have h := disjointBoundaries.finrank_homology_add_ranks
  have h₂ : disjointBoundaries.d₂.rank = 1 := by
    rw [show disjointBoundaries.d₂ = diagonal first from rfl, rank_diagonal]
    decide
  have h₁ : disjointBoundaries.d₁.rank = 1 := by
    rw [show disjointBoundaries.d₁ = diagonal last from rfl, rank_diagonal]
    decide
  omega

example : finrank (ZMod 2) disjointBoundaries.Cohomology = 1 := by
  rw [← disjointBoundaries.finrank_homology_eq_cohomology]
  have h := disjointBoundaries.finrank_homology_add_ranks
  change finrank (ZMod 2) disjointBoundaries.Homology + (diagonal first).rank +
    (diagonal last).rank = 3 at h
  rw [rank_diagonal, rank_diagonal] at h
  change _ + 1 + 1 = 3 at h
  omega

example : hammingNorm (fun i : Fin 3 => if i = 1 then (0 : ZMod 2) else 1) = 2 := by decide

-- Unequal outer dimensions force dualization to swap the two maps as well as transpose them.
private def rectangular : BinaryShortComplex 1 3 2 where
  d₂ i _ := if i = 2 then 0 else 1
  d₁ i j := if i = 0 ∧ j ≠ 2 then 1 else 0
  comp_zero := by decide

example : rectangular.dual.d₂ 1 0 = 1 ∧ rectangular.dual.d₂ 1 1 = 0 ∧
    rectangular.dual.d₁ 0 1 = 1 ∧ rectangular.dual.d₁ 0 2 = 0 := by decide

-- The zero middle space is allowed; there is no positive-dimension assumption.
example (C : BinaryShortComplex 5 0 2) : finrank (ZMod 2) C.Homology = 0 := by
  have := C.finrank_homology_add_ranks
  omega
