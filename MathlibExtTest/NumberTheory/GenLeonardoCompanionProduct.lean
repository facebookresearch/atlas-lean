/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.GenLeonardoRecurrence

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

-- At the first admissible index and k = 2, M₂ = 8 and M₀ = −1; both sides equal 12.
example :
    genLeonardo 2 1 * genLeonardoCompanion 2 2 - genLeonardo 2 2 * genLeonardoCompanion 2 0 = 12 ∧
      3 * genLeonardo 2 2 - 2 * genLeonardo 2 1 + 2 = 12 := by
  rw [genLeonardoCompanion_rec 2 0, genLeonardo_one, genLeonardo_two,
    genLeonardoCompanion_one, genLeonardoCompanion_zero]
  norm_num

-- With k = −3 and n = 2, (L₂, L₃, L₄) = (−1, −3, −7) and (M₁, M₃) = (0, −8).
example :
    genLeonardo (-3) 2 * genLeonardoCompanion (-3) 3 -
        genLeonardo (-3) 3 * genLeonardoCompanion (-3) 1 = 8 ∧
      (-2) * genLeonardo (-3) 4 + 3 * genLeonardo (-3) 2 - 3 = 8 := by
  have h₂ : genLeonardo (-3) 2 = -1 := by norm_num [genLeonardo_two]
  have h₃ : genLeonardo (-3) 3 = -3 := by
    norm_num [genLeonardo_rec (-3) 1, h₂, genLeonardo_one]
  have h₄ : genLeonardo (-3) 4 = -7 := by norm_num [genLeonardo_rec (-3) 2, h₂, h₃]
  rw [genLeonardoCompanion_rec (-3) 1, genLeonardoCompanion_rec (-3) 0,
    genLeonardoCompanion_one, genLeonardoCompanion_zero, h₂, h₃, h₄]
  norm_num

example :
    genLeonardo 2 2 * genLeonardoCompanion 2 3 - genLeonardo 2 3 * genLeonardoCompanion 2 1 =
      3 * genLeonardo 2 4 - 2 * genLeonardo 2 2 + 2 :=
  genLeonardo_cross 2 2 (by decide)
