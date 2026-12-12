/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OverlappingSourceOutputQuotas
import Mathlib.Tactic

/-! # Joint output quotas on intersecting flat sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, Definition 6.9, k-sources, p. 173; deterministic extraction, p. 175. Vadhan studies deterministic processing of flat sources. The two-support quota feasibility interval and construction with abstention are proved here. -/

namespace OverlappingSourceOutputQuotasTest
open MathlibExt.InformationTheory.OverlappingSourceOutputQuotas
example : fits (fun _ : Unit ↦ 4) (fun _ ↦ 5) 2 3 2 2 := by
  apply (interval _ _ _ _ _ _).mpr; simp
end OverlappingSourceOutputQuotasTest
