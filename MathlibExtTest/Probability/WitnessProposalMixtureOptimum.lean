/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WitnessProposalMixtureOptimum
import Mathlib.Tactic

/-! # Variance-optimal mixtures of two counting proposals

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, witnessed union counting, pp. 29–30; §3.5.4, variance of sampled scores, pp. 68–69. Vadhan samples clause-assignment witnesses for union counting. The two-proposal design and its exact optimality conditions are proved here. -/

open MathlibExt.Probability.WitnessProposalMixtureOptimum
namespace WitnessProposalMixtureOptimumTest
-- For equal proposals the second moment is independent of the mixture.
example (t : ℝ) : moment (fun _ : Unit ↦ 1) (fun _ ↦ 1) (fun _ ↦ 3) t=9 := by
  norm_num [moment]
end WitnessProposalMixtureOptimumTest
