/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WalkKernelInsertionIdentity
import Mathlib.Tactic

/-! # Occupancy-sensitive perturbations of finite walks

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.4.2, p. 36 (the random-walk matrix and the step π ↦ πM); §6.1.1,
Definition 6.2, p. 169. Vadhan defines transition rows and statistical distance. The signed
finite-horizon insertion identity and local oscillation bound are derived here. -/

open MathlibExt.Probability.WalkKernelInsertionIdentity Finset
namespace WalkKernelInsertionIdentityTest
-- A changed row is unreachable from false under this walk. Starting there both terminal
-- values agree, although the payoff from true changes by one at the first step.
private def P (_ : ℕ) (i j : Bool) : ℝ := if i=j then 1 else 0
private def Q (_ : ℕ) (_ j : Bool) : ℝ := if j then 0 else 1
private def g (i : Bool) : ℝ := if i then 1 else 0
example : val P g 2 false=val Q g 2 false ∧ val P g 1 true-val Q g 1 true=1 := by
  norm_num [MathlibExt.Probability.WalkKernelInsertionIdentity.val,act,P,Q,g,Fintype.sum_bool]
end WalkKernelInsertionIdentityTest
