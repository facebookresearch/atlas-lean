/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PublicLabelSelectiveAbort
import Mathlib.Tactic

/-! # Selective abort after a public label and a fair bit

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Vadhan compares joint distributions to a uniform output independent of public information. This extremum is for bit-dependent postselection with a fixed survival profile, not a universal extraction construction. -/

open MathlibExt.Probability.PublicLabelSelectiveAbort
namespace PublicLabelSelectiveAbortTest
-- At a single public label, accept only the false output of an initially fair bit.
-- Half the trials return, and the returned bit has distance one half from fair.
example : distance (fun _ : Unit ↦ 1) (fun _ ↦ 1/2) (fun _ ↦ 1) (fun _ ↦ 0) (1/2)=1/2 := by
  norm_num [distance]
end PublicLabelSelectiveAbortTest
