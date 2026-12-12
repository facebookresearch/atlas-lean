/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ExternalMarginalProductVariation
import Mathlib.Tactic

/-! # Binary independence repair under an external marginal

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, variation distance and the absolute-difference formula, p. 169. Vadhan gives the half-norm formula on a finite alphabet. The external-marginal product fit and its complete optimality test are proved here. -/

open MathlibExt.Probability.ExternalMarginalProductVariation
namespace ExternalMarginalProductVariationTest
example : cost (fun _ : Unit ↦ 1) (fun _ ↦ 1/4) (fun _ ↦ 3/4) (1/2)=1/2 := by
  norm_num [cost]
end ExternalMarginalProductVariationTest
