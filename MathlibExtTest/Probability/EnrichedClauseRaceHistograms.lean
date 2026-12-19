/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EnrichedClauseRaceHistograms
import Mathlib.Tactic

/-! # Enriched two-color witness races

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, clause-assignment sampling, p. 30. Vadhan samples clause and assignment pairs. The coupled witness competitions and their multiplicity inverse are derived here. -/

namespace EnrichedClauseRaceHistogramsTest
open MathlibExt.Probability.EnrichedClauseRaceHistograms

example : red {(2,1)} (fun _ ↦ 1) 1 1 = 1/2 := by norm_num [red]

end EnrichedClauseRaceHistogramsTest
