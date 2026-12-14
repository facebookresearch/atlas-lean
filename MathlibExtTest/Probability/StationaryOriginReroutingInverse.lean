/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StationaryOriginReroutingInverse
import Mathlib.Tactic

/-! # Stationary populations after one-row rerouting

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, random walks and stationary mass, pp. 35–37. Vadhan describes finite walks and stationary distributions. The controlled rerouting experiment and its reconstruction formula are proved here. -/

open MathlibExt.Probability.StationaryOriginReroutingInverse
namespace StationaryOriginReroutingInverseTest
example : route (1 : Matrix Bool Bool ℝ) false true (1/3) false true=1/3 := by
  norm_num [route,Matrix.one_apply]
end StationaryOriginReroutingInverseTest
