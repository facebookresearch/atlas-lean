/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.IntervalOracleMinimaxRadius
import Mathlib.Tactic

/-! # Minimax inspection of an interval-bounded oracle

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Proposition 2.25, pp. 24–25. Vadhan proves a query obstruction for additive oracle averaging. The sharp heterogeneous-interval minimax radius and matching nonadaptive estimator are derived here. -/

open MathlibExt.Probability.IntervalOracleMinimaxRadius Finset
namespace IntervalOracleMinimaxRadiusTest
-- With widths four and one, spending one probe on the wide interval leaves minimax
-- radius one half; inspecting the narrow one instead leaves radius two.
private def w (i : Bool) : ℝ := if i then 4 else 1
example : width w {true}/2=1/2 ∧ width w {false}/2=2 := by
  have e : ({true} : Finset Bool)ᶜ={false} := by decide +kernel
  have d : ({false} : Finset Bool)ᶜ={true} := by decide +kernel
  norm_num [width,e,d,w]
end IntervalOracleMinimaxRadiusTest
