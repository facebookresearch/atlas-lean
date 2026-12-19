/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SharedFallbackOracleEnergy
import Mathlib.Tactic

/-! # Self-consistent shared fallback oracle readings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan asks for a population mean from oracle queries. The hidden score and shared-donor routing inverse is derived here. -/

namespace SharedFallbackOracleEnergyTest
open MathlibExt.Probability.SharedFallbackOracleEnergy

example : registers 2 3 (-1) (1/3) = (0,1) := by norm_num [registers]

end SharedFallbackOracleEnergyTest
