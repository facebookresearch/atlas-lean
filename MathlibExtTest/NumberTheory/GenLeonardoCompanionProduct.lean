/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.GenLeonardoCompanionProduct

open MetaMathlibExt

-- At k = 2 the zeroth product is −1, computed from the initial values and recurrence.
example :
    genLeonardo 2 0 * genLeonardoCompanion 2 0 = -1 ∧
      (2 + 1) * genLeonardo 2 (2 * 0 + 1) - 2 * genLeonardo 2 (0 + 3) + 2 * (2 * 2 + 1) = -1 := by
  have h₁ := genLeonardo_one 2
  have h₂ : genLeonardo 2 2 = 4 := by norm_num [genLeonardo_two]
  have h₀ : genLeonardo 2 0 = 1 := by
    have h := genLeonardo_rec 2 0
    norm_num [h₁, h₂] at h
    omega
  have h₃ : genLeonardo 2 3 = 7 := by norm_num [genLeonardo_rec 2 1, h₁, h₂]
  constructor
  · norm_num [h₀, genLeonardoCompanion_zero]
  · norm_num [h₁, h₃]

-- At the next index the product is 5; the right-hand side uses L₃ = 7 and L₄ = 13.
example :
    genLeonardo 2 1 * genLeonardoCompanion 2 1 = 5 ∧
      (2 + 1) * genLeonardo 2 (2 * 1 + 1) - 2 * genLeonardo 2 (1 + 3) + 2 * (2 * 2 + 1) = 5 := by
  have h₁ := genLeonardo_one 2
  have h₂ : genLeonardo 2 2 = 4 := by norm_num [genLeonardo_two]
  have h₃ : genLeonardo 2 3 = 7 := by norm_num [genLeonardo_rec 2 1, h₁, h₂]
  have h₄ : genLeonardo 2 4 = 13 := by norm_num [genLeonardo_rec 2 2, h₂, h₃]
  constructor
  · norm_num [h₁, genLeonardoCompanion_one]
  · norm_num [h₃, h₄]

example :
    genLeonardo 2 1 * genLeonardoCompanion 2 1 =
      3 * genLeonardo 2 3 - 2 * genLeonardo 2 4 + 10 :=
  genLeonardo_mul_companion 2 1
