/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairedVoteCouplingExtrema
import Mathlib.Tactic

/-! # Extremal dependence for paired votes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §8.1, Definition 8.3, pp. 288–289; §2.2.3, Proposition 2.22, pp. 22–23. Vadhan studies tails of sums of independent Bernoulli variables. The within-pair dependence model, endpoint extrema and response identity are proved here. -/

open MathlibExt.Probability.PairedVoteCouplingExtrema
namespace PairedVoteCouplingExtremaTest
-- Fair marginals can force exactly one success, or can give two with probability one half.
example : value [(1/2,1/2,0)] (fun k ↦ if k=2 then 1 else 0) 0=0 ∧
    value [(1/2,1/2,1/2)] (fun k ↦ if k=2 then 1 else 0) 0=1/2 := by norm_num [value,pairStep]
end PairedVoteCouplingExtremaTest
