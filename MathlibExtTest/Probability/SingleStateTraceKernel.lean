/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SingleStateTraceKernel
import Mathlib.Tactic

/-! # Removing a state from a finite walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite transition rows, pp. 35–36 and Definition 2.50, p. 37. Vadhan develops finite walk matrices and stationary laws. The geometric excursion kernel and the stationary extension from its visible part are derived here. -/

open MathlibExt.Probability.SingleStateTraceKernel
namespace SingleStateTraceKernelTest
-- A single visible state reaches the hidden state with probability one half. The latter
-- holds with probability three quarters, but ignoring all hidden visits gives a unit row.
example : traceRow (fun _ _ : Unit ↦ 1/2) (fun _ ↦ 1/2) (fun _ ↦ 1/4) (3/4) () () = 1 := by
  norm_num [traceRow]
end SingleStateTraceKernelTest
