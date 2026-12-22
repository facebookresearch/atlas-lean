/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SkewJitterQuadraticSymbols
import Mathlib.Tactic

/-! # Quadratic evaluations with a skew address error

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan encodes polynomial messages using evaluations. The two-moment inverse with skew perturbations of the evaluation site is derived here. -/

namespace SkewJitterQuadraticSymbolsTest
open MathlibExt.InformationTheory.SkewJitterQuadraticSymbols

example : sample 1 0 0 1 2 3 0=(2,5) := by norm_num [sample]

end SkewJitterQuadraticSymbolsTest
