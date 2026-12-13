/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.VetoAuditPayoffReconstruction
import Mathlib.Tactic

/-! # Leave-one-out readouts of a vetoed oracle menu

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan studies oracle sampling for mean estimation. The named probe-veto game and its inverse audit are derived here. -/

namespace VetoAuditPayoffReconstructionTest
open MathlibExt.Probability.VetoAuditPayoffReconstruction

example : value (Finset.univ : Finset Bool) (fun _ ↦ 2)=1 := by
  norm_num [value,Fintype.sum_bool]

end VetoAuditPayoffReconstructionTest
