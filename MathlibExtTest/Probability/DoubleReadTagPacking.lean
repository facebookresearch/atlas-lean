/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DoubleReadTagPacking
import Mathlib.Tactic

/-! # Packing distinguishable levels of a repeated binary tag

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan defines
statistical distance and relates it to the half-norm. The optimization over a common binary tag
calibration is local. -/

namespace DoubleReadTagPackingTest
open MathlibExt.Probability.DoubleReadTagPacking

example : distance 0 (1 / 4) = 7 / 16 ∧ distance (1 / 4) (3 / 4) = 1 / 2 := by
  norm_num [distance]

end DoubleReadTagPackingTest
