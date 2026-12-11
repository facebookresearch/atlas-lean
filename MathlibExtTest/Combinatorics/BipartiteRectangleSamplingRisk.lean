/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BipartiteRectangleSamplingRisk
import Mathlib.Tactic

/-! # Variance of a random bipartite rectangle

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1.3, Lemma 4.15 on counts between vertex sets, pp. 89–90; §3.5.4, variance expansion, pp. 68–69. Vadhan bounds edge discrepancies on fixed vertex sets from spectral information. This fluctuation identity instead randomizes the two sets and keeps the edge table fixed; no expansion is assumed. -/

open MathlibExt.Combinatorics.BipartiteRectangleSamplingRisk
namespace BipartiteRectangleSamplingRiskTest
-- With one unit edge and independent fair inclusion at both ends, the sampled
-- edge mass is a Bernoulli quarter. Row, column and interaction each contribute 1/16.
example : edges (fun _ _ : Unit ↦ 1) (fun _ ↦ 1/2) (fun _ ↦ 1/2)=1/4 ∧
    (1/4:ℝ)-(1/4)^2=1/16+1/16+1/16 := by norm_num [edges]
end BipartiteRectangleSamplingRiskTest
