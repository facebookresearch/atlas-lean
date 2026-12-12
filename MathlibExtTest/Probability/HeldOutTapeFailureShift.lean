/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HeldOutTapeFailureShift
import Mathlib.Tactic

/-! # Conditional held-out risk after a common tape passes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.2, Proposition 3.5, p. 53; §2.3.1, uniform sampling, p. 24. Vadhan gives a sufficient condition for fixing one tape correct on every input. The held-out audit without replacement and dispersion threshold are proved here. -/

open MathlibExt.Probability.HeldOutTapeFailureShift
namespace HeldOutTapeFailureShiftTest
-- A single tape failing on exactly one of two inputs has one ordered pass-then-fail pair.
example : passFail (fun _ : Unit ↦ 1) (fun _ ↦ ({true} : Finset Bool))=1 := by
  norm_num [passFail,Fintype.sum_bool,Finset.filter_insert]
end HeldOutTapeFailureShiftTest
