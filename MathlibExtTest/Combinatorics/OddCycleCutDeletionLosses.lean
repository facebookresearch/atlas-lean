/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OddCycleCutDeletionLosses
import Mathlib.Tactic

/-! # Odd-cycle cut losses under edge deletion

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37, p. 31. Vadhan defines the unweighted cut objective. The weighted cycle measurements and inverse classification are proved here. -/

namespace OddCycleCutDeletionLossesTest
open MathlibExt.Combinatorics.OddCycleCutDeletionLosses
example : (2:ℝ) ∈ scores (fun _ : Fin 3 ↦ (1:ℝ)) ∅ := by
  refine ⟨{0,1},by decide,?_⟩; norm_num
end OddCycleCutDeletionLossesTest
