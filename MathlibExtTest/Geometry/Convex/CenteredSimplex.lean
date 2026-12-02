/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Convex.CenteredSimplex
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open Set MathlibExt.Geometry.CenteredSimplex
open scoped BigOperators

-- A vertex where both the sum bound and one coordinate bound are equalities.
example : (![2, -1] : Fin 2 → ℝ) ∈ centeredSimplex 2 := by
  rw [mem_centeredSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two]
  norm_num

-- A point violating only the sum bound.
example : (![1, 1] : Fin 2 → ℝ) ∉ centeredSimplex 2 := by
  rw [mem_centeredSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two]
  norm_num

-- A point violating only a coordinate bound.
example : (![-2, 0] : Fin 2 → ℝ) ∉ centeredSimplex 2 := by
  rw [mem_centeredSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two]
  norm_num

-- This preimage is strictly inside the solid simplex (its coordinates sum to `3 / 4`).
example : (dilation 2).symm ![-1 / 4, 1 / 2] = ![1 / 4, 1 / 2] := by
  apply funext
  rw [Fin.forall_fin_two]
  norm_num [dilation_symm_apply]

example : (![-1 / 4, 1 / 2] : Fin 2 → ℝ) ∈ centeredSimplex 2 := by
  refine ⟨![1 / 4, 1 / 2], ?_, ?_⟩
  · rw [mem_solidSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two]
    norm_num
  · apply funext
    rw [Fin.forall_fin_two]
    norm_num [dilation_apply]

example : centeredSimplex 0 = {(0 : Fin 0 → ℝ)} := centeredSimplex_zero

example : Convex ℝ (centeredSimplex 2) := convex_centeredSimplex 2

example : IsCompact (centeredSimplex 2) := isCompact_centeredSimplex 2

example : (![-1 / 4, 1 / 2] : Fin 2 → ℝ) ∈ interior (centeredSimplex 2) := by
  apply mem_interior_centeredSimplex_of_lt
  · rw [Fin.forall_fin_two]
    norm_num
  · rw [Fin.sum_univ_two]
    norm_num

example : (interior (centeredSimplex 2)).Nonempty := interior_centeredSimplex_nonempty 2

example : (0 : Fin 0 → ℝ) ∈ interior (centeredSimplex 0) :=
  zero_mem_interior_centeredSimplex 0
