/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AttenuatedBoundaryExcursionPeeling
import Mathlib.Tactic

/-! # Boundary return moments under unknown attenuation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan models walks through transitions. The truncated excursion hierarchy, geometric attenuation and budget-calibrated recovery are derived here. -/

namespace AttenuatedBoundaryExcursionPeelingTest
open MathlibExt.Probability.AttenuatedBoundaryExcursionPeeling

example : hierarchy (fun _ ↦ 1) (fun _ ↦ 0) 1 (fun _ _ ↦ 1) := by
  simp [hierarchy]

end AttenuatedBoundaryExcursionPeelingTest
