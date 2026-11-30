/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.OddsRatioCollapsibility
import Mathlib.Tactic.NormNum

open Domains.Biology.StatisticalGenetics.OddsRatioCollapsibility (odds_eq_iff)
open WantedExt.Biology.StatisticalGenetics.OddsRatioCollapsibilityWanted
  (odds marginalOddsRatio_eq_of_no_assoc)

private noncomputable def risks (x _z : Bool) : ℝ :=
  if x then 1 / 2 else 1 / 4

private theorem odds_half : odds (1 / 2) = 1 :=
  (odds_eq_iff _ _ (by norm_num)).2 (by norm_num)

private theorem odds_quarter : odds (1 / 4) = 1 / 3 :=
  (odds_eq_iff _ _ (by norm_num)).2 (by norm_num)

-- Independently compute the two mixtures, then their odds ratio.
example :
    odds ((2 / 3 : ℝ) * risks true true + (1 - 2 / 3) * risks true false) /
      odds ((2 / 3 : ℝ) * risks false true + (1 - 2 / 3) * risks false false) = 3 := by
  have ht : (2 / 3 : ℝ) * risks true true + (1 - 2 / 3) * risks true false = 1 / 2 := by
    norm_num [risks]
  have hf : (2 / 3 : ℝ) * risks false true + (1 - 2 / 3) * risks false false = 1 / 4 := by
    norm_num [risks]
  rw [ht, hf, odds_half, odds_quarter]
  norm_num

-- Client check at an endpoint: the stratum hypotheses imply the same ratio at weight one.
example :
    odds (1 * risks true true + (1 - 1) * risks true false) /
      odds (1 * risks false true + (1 - 1) * risks false false) = 3 := by
  apply marginalOddsRatio_eq_of_no_assoc 1 (by norm_num) (by norm_num)
  · intro x z
    cases x <;> norm_num [risks]
  · intro x z
    cases x <;> norm_num [risks]
  · intro z
    norm_num [risks, odds_half, odds_quarter]
  · intro x
    rfl
