/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PalmParityPolynomialBaselines
import Mathlib.Tactic

/-! # Load-weighted parity sweeps with drifting readouts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static address hashing, p. 67. Vadhan uses a table of hash addresses. The ordinary and size-biased bucket exposure model and polynomial-drift ambiguity threshold are derived here. -/

namespace PalmParityPolynomialBaselinesTest
open MathlibExt.Combinatorics.PalmParityPolynomialBaselines

example : readout (fun i ↦ if i=2 then 3 else 0) 0 0 1 2 1=(0,-12) := by norm_num [readout]

end PalmParityPolynomialBaselinesTest
