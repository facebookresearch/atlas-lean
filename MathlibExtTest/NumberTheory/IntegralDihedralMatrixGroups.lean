/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IntegralDihedralMatrixGroups

open MetaMathlibExt Matrix

example : ∃ H : Subgroup (Matrix (Fin 2) (Fin 2) ℤ)ˣ, Nat.card H = 12 := by
  obtain ⟨A, B, S, _, _, _, _, _, _, _, _, _, _, _, h⟩ :=
    integral_dihedral_matrix_groups_eight_twelve
  exact ⟨_, h⟩
