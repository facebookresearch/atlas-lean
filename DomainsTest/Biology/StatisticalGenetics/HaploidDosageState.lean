/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.HaploidDosageState

open WantedExt.Biology.StatisticalGenetics.HaploidDosageEmissionWanted

-- State 0 differs from the haplotype pairings.
example : (none : State) ≠ some (true, true) := by
  decide

-- Distinct pairings are distinct states.
example : (some (true, false) : State) ≠ some (false, true) := by
  decide
