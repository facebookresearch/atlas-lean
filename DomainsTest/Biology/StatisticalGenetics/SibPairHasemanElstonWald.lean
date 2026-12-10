/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.SibPairHasemanElstonWald
import Mathlib.Tactic.NormNum

open WantedExt.Biology.SibPairHasemanElstonWanted

-- Ground values of the Wald noncentrality: effect squared over sampling variance.
example : waldNoncentrality 2 4 = 1 := by
  norm_num [waldNoncentrality]

example : waldNoncentrality (-3) 9 = 1 := by
  norm_num [waldNoncentrality]
