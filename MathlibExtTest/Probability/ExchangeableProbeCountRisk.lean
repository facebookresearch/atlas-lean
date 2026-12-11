/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ExchangeableProbeCountRisk
import Mathlib.Tactic

/-! # Risk of exchangeable probe multiplicities

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Proposition 3.28, p. 68. Vadhan analyzes averaging with independent or pairwise independent observations. Here the probes may repeat and be dependent; homogeneous second moments of their counts suffice. -/

open MathlibExt.Probability.ExchangeableProbeCountRisk Finset
namespace ExchangeableProbeCountRiskTest
-- Draw one fair bit and use it for both probes. Counts are exchangeable but probes are
-- not independent. On the centered sign score their sum has mean zero and squared risk four.
private def c (s i : Bool) : ℕ := if i=s then 2 else 0
private def f (i : Bool) : ℝ := if i then 1 else -1
example : (∑ s : Bool,(1/2:ℝ)*(obs c f s)^2)=4 := by norm_num [obs,c,f,Fintype.sum_bool]
end ExchangeableProbeCountRiskTest
