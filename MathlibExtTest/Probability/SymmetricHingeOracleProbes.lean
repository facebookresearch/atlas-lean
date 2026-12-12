/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SymmetricHingeOracleProbes
import Mathlib.Tactic

/-! # Symmetric mean probes for convex hinge oracles

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan formulates an oracle mean estimation problem. The deterministic continuous hinge class and its minimax two-probe design are derived here. -/

namespace SymmetricHingeOracleProbesTest
open MathlibExt.Probability.SymmetricHingeOracleProbes

example : err (1/4) (1/2)=0 ∧ err (1/4) (1/4)=1/32 := by norm_num [err]

end SymmetricHingeOracleProbesTest
