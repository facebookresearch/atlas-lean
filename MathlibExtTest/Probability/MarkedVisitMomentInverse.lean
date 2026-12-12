/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkedVisitMomentInverse
import Mathlib.Tactic

/-! # Inverting marked-state occupation moments

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transitions and first visits, pp. 35–37. Vadhan defines hitting times of finite walks. The marked visit-count moments and their inversion given the stopped balance equations are proved here. -/

open MathlibExt.Probability.MarkedVisitMomentInverse
namespace MarkedVisitMomentInverseTest
-- A different current state contributes no visit.
example : mark false true = 0 := by simp [mark]
end MarkedVisitMomentInverseTest
