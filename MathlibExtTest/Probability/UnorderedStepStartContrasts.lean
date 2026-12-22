/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnorderedStepStartContrasts
import Mathlib.Tactic

/-! # Recovering orientation in unordered walk-step samples

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, transition matrix of a finite walk, pp. 35–37. Vadhan describes directed walk transition matrices. The two-start unordered observation and circulation ambiguity are proved here. -/

open MathlibExt.Probability.UnorderedStepStartContrasts
namespace UnorderedStepStartContrastsTest
-- A deterministic flip contributes both directions to an unordered observation.
example (u : Bool → ℝ) : readout u (fun i j ↦ if i=j then 0 else 1) true false=u true+u false := by
  simp [readout]
end UnorderedStepStartContrastsTest
