/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnsignedQuotaHingeRuler
import Mathlib.Tactic

/-! # Unsigned forced-versus-forbidden quota probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1, Definition 6.2, p. 169. Vadhan compares laws using event tests. Here tests have fixed cardinality, and only changes when a label is forced or forbidden are observed. -/

namespace UnsignedQuotaHingeRulerTest
open MathlibExt.Probability.UnsignedQuotaHingeRuler

example : ratio 2 0 = ratio 2 2 ∧ ratio 2 (-2) = 2/3 := by norm_num [ratio]

end UnsignedQuotaHingeRulerTest
