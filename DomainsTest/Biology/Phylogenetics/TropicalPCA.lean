/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.TropicalPCA
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the tropical metric and projection
-/

open Finset Domains.Biology.Phylogenetics.TropicalPCA

private def x : Fin 3 → ℝ
  | 0 => 0
  | 1 => 2
  | 2 => 5

private def y : Fin 3 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 1

-- d_tr(x, y) = max(0, 1, 4) − min(0, 1, 4) = 4 − 0 = 4.
example : tropicalDist x y = 4 := by
  have hs : (univ.sup' univ_nonempty fun i => x i - y i) = 4 := by
    apply le_antisymm
    · exact sup'_le _ _ fun i _ => by fin_cases i <;> norm_num [x, y]
    · have h := le_sup' (fun i => x i - y i) (mem_univ (2 : Fin 3))
      have e : x (2 : Fin 3) - y (2 : Fin 3) = 4 := by norm_num [x, y]
      rw [e] at h; exact h
  have hi : (univ.inf' univ_nonempty fun i => x i - y i) = 0 := by
    apply le_antisymm
    · have h := inf'_le (fun i => x i - y i) (mem_univ (0 : Fin 3))
      have e : x (0 : Fin 3) - y (0 : Fin 3) = 0 := by norm_num [x, y]
      rw [e] at h; exact h
    · exact le_inf' _ _ fun i _ => by fin_cases i <;> norm_num [x, y]
  rw [tropicalDist, hs, hi]; norm_num

-- The tropical metric vanishes on the diagonal and is nonnegative.
example : tropicalDist x x = 0 := tropicalDist_self x

example : 0 ≤ tropicalDist x y := tropicalDist_nonneg x y

-- Symmetry holds concretely.
example : tropicalDist x y = tropicalDist y x := tropicalDist_comm x y

-- A single vertex `s 0 = y`: the projection never exceeds `x`, and it lies in the span.
private def s : Fin 1 → Fin 3 → ℝ
  | 0 => y

example : ∀ i, tropicalProjection s x i ≤ x i := fun i => tropicalProjection_le s x i

example : InTropicalSpan s (tropicalProjection s x) := tropicalProjection_mem_span s x
