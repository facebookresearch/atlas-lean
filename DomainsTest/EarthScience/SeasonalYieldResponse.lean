/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.SeasonalYieldResponse
import Mathlib.Tactic.NormNum

/-!
# Seasonal yield response checks

Test the zero-yield boundary, an intermediate deficit and full water supply.
-/

open EarthScience

example : (seasonalYieldResponse 1 0 120 8 0 400 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).val ⟨1, by norm_num⟩ = 0 := by
  norm_num [seasonalYieldResponse]

example : (seasonalYieldResponse 1 0 120 8 300 400 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).val ⟨1.5, by norm_num⟩ = 5 := by
  norm_num [seasonalYieldResponse]

example : (seasonalYieldResponse 1 0 120 8 400 400 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).val ⟨2, by norm_num⟩ = 8 := by
  norm_num [seasonalYieldResponse]
