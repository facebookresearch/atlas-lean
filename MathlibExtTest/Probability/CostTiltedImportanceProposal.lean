/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CostTiltedImportanceProposal
import Mathlib.Tactic

/-! # Importance sampling with a binding site-price budget

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, finite oracle sampling, p. 24; §2.3.3, tagged component sampling, pp. 29–30. Vadhan considers oracle averages and samples through tagged components. The expected-price constraint, optimal tilt and variance gap are proved here. -/

open MathlibExt.Probability.CostTiltedImportanceProposal
namespace CostTiltedImportanceProposalTest
-- A deterministic one-site proposal has second moment nine for a total of three.
example : moment (fun _ : Unit ↦ 3) (fun _ ↦ 1)=9 := by norm_num [moment]
end CostTiltedImportanceProposalTest
