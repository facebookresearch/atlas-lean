/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CycleDepartureFlowInversion
import Mathlib.Tactic

/-! # Reconstruction of cycle edge flows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, undirected graph walks, pp. 35–36. Vadhan describes undirected walks and their transition matrices. The inverse problem from departure masses and its parity alternatives are proved here. -/

open MathlibExt.Probability.CycleDepartureFlowInversion
namespace CycleDepartureFlowInversionTest
-- All three departure masses equal two. The unit edge flow closes, unlike zero initial flow.
example : edgeFlow (fun _ ↦ 2) 1 3=1 ∧ edgeFlow (fun _ ↦ 2) 0 3=2 := by norm_num [edgeFlow]
end CycleDepartureFlowInversionTest
