/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.ConstrainedMLCisMR

/-! # Five-variant support and mean probes -/

open StatisticalGenetics.CisMR

example : (fiveAlternative 1).invalid.card < fiveTruth.invalid.card := by
  rw [(five_alternative_fit (by decide : 0 < 1)).1, five_plurality.1]
  decide

example : (fiveAlternative 100).exposure 4 = 1 / 1000 ∧
    (fiveAlternative 100).outcome 4 = 1 / 10 := by
  rw [(five_alternative_fit (by decide : 0 < 100)).2]
  norm_num [fiveAlternative, fiveTruth, Parameter.outcome]
