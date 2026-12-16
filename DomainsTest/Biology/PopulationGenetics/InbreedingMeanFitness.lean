/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.InbreedingMeanFitness
import Mathlib.Tactic.NormNum

/-!
# Tests for mean fitness under inbreeding

At `p = 1/2` with Falconer's values `a = 1`, `d = 1/2` and `F = 1`, the inbreeding depression is
`2 · (1/2) · (1/2) · (1/2) · 1 = 1/4`.
-/

namespace DomainsTest.Biology.PopulationGenetics.InbreedingMeanFitness

open Domains.Biology.PopulationGenetics.InbreedingMeanFitness

example :
    ((1 / 2 : ℝ) ^ 2 + 0 * (1 / 2) * (1 - 1 / 2)) * 1 +
        2 * (1 / 2) * (1 - 1 / 2) * (1 - 0) * (1 / 2) +
        ((1 - 1 / 2) ^ 2 + 0 * (1 / 2) * (1 - 1 / 2)) * (-1) -
      (((1 / 2 : ℝ) ^ 2 + 1 * (1 / 2) * (1 - 1 / 2)) * 1 +
        2 * (1 / 2) * (1 - 1 / 2) * (1 - 1) * (1 / 2) +
        ((1 - 1 / 2) ^ 2 + 1 * (1 / 2) * (1 - 1 / 2)) * (-1)) = 1 / 4 := by
  rw [(meanFitness_inbreeding (1 / 2)).2.2.1 1 1 (1 / 2)]
  norm_num

end DomainsTest.Biology.PopulationGenetics.InbreedingMeanFitness
