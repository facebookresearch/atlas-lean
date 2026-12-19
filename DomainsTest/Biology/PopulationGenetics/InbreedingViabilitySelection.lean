/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.InbreedingViabilitySelection
import Mathlib.Tactic.NormNum

/-!
# Tests for viability selection under inbreeding

Under complete inbreeding (`F = 1`) with `s = 1` and `p = 1/2`, the mean viability is `3/2` and
the frequency change is the haploid one, `(1/2)(1/2)/(3/2) = 1/6`, whatever `h` is.
-/

namespace DomainsTest.Biology.PopulationGenetics.InbreedingViabilitySelection

open MathlibExt.Biology.PopulationGenetics.Inbreeding

example (h : ℝ) :
    (((1 / 2 : ℝ) ^ 2 + 1 * (1 / 2) * (1 - 1 / 2)) * (1 + 1) +
        (1 / 2) * (1 - 1 / 2) * (1 - 1) * (1 + h * 1)) /
      (1 + 1 * ((1 / 2) ^ 2 + 1 * (1 / 2) * (1 - 1 / 2)) +
        2 * h * 1 * (1 / 2) * (1 - 1 / 2) * (1 - 1)) - 1 / 2 = 1 / 6 := by
  rw [(inbredSelection_change (1 / 2) 1 1 h (by norm_num)).2.2 rfl]
  norm_num

end DomainsTest.Biology.PopulationGenetics.InbreedingViabilitySelection
