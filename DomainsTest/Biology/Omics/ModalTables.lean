/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Omics.ModalTables
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the modal-table definitions -/

namespace DomainsTest.Biology.Omics.ModalTables

open Domains.Biology.Omics.ModalTables

/-- A table whose three lowered cells `t 1 0`, `t 0 2` and `t 2 1` are positive. -/
def t₀ : Matrix (Fin 3) (Fin 3) ℕ := !![2, 1, 1; 1, 2, 1; 1, 1, 2]

-- The score counts concordant minus discordant signed predictions: `2 + 2 - (1 + 1)`.
example : correctnessScore3 t₀ = 2 := by decide

-- `σ₁` raises `t 0 1` and lowers `t 1 0` by one.
example : sigma1 t₀ 0 1 = 2 ∧ sigma1 t₀ 1 0 = 0 := by decide

-- `σ₁` keeps every row sum and every column sum of `t₀`.
example : ∀ a : Fin 3, ∑ b : Fin 3, sigma1 t₀ a b = ∑ b : Fin 3, t₀ a b := by decide
example : ∀ b : Fin 3, ∑ a : Fin 3, sigma1 t₀ a b = ∑ a : Fin 3, t₀ a b := by decide

-- `σ₁` keeps the score and the diagonal cells `t 0 0` and `t 1 1` of `t₀`.
example : correctnessScore3 (sigma1 t₀) = correctnessScore3 t₀ := by decide
example : sigma1 t₀ 0 0 = t₀ 0 0 ∧ sigma1 t₀ 1 1 = t₀ 1 1 := by decide

-- The all-zero table has weight `1`.
example : tableProb3 0 = 1 := by simp [tableProb3]

end DomainsTest.Biology.Omics.ModalTables
