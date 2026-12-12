/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DeletedAtomCollisionExtrema
import Mathlib.Tactic

/-! # Residual collision after one label is excluded

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, collision probability and entropy comparisons, pp. 171–172. Vadhan discusses collision probability as an entropy statistic. The single-label conditioning and exact ordering of its effects are proved here. -/

open MathlibExt.Probability.DeletedAtomCollisionExtrema
namespace DeletedAtomCollisionExtremaTest
-- Removing either atom of a fair two-point law leaves a point mass.
example : residual (fun _ : Bool ↦ 1/2) true=1 := by
  have e : Finset.univ.erase true={false} := by decide
  norm_num [MathlibExt.Probability.DeletedAtomCollisionExtrema.residual,e]
end DeletedAtomCollisionExtremaTest
