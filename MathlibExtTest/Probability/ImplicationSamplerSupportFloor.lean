/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ImplicationSamplerSupportFloor
import Mathlib.Tactic

/-! # Ticket floors for joint masks in a paired implication sampler

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, Definition 3.29, p. 71. Vadhan defines averaging samplers in terms of bounded tests. The integral support-floor criterion for a bank of implication-constrained reports is local. -/

namespace ImplicationSamplerSupportFloorTest
open Finset MathlibExt.Probability.ImplicationSamplerSupportFloor

-- Two reports depend on a common root. Exactly five of the eight masks are legal.
example : (menu (fun i j : Fin 3 ↦ i=0 ∧ j≠0)).card = 5 := by decide

end ImplicationSamplerSupportFloorTest
