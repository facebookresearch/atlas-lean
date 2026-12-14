/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OddBlockReturnOrderAudit
import Mathlib.Tactic

/-! # Pooled return audit for order effects of two long update blocks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan studies walks via transition powers. The odd-block return comparison detecting commutation of two update rules is local. -/

namespace OddBlockReturnOrderAuditTest
open Matrix

-- Two deterministic transposition kernels commute after even blocks, but not after odd ones.
example : let A : Matrix (Fin 3) (Fin 3) ℤ := !![0,1,0;1,0,0;0,0,1]
    let B : Matrix (Fin 3) (Fin 3) ℤ := !![1,0,0;0,0,1;0,1,0]
    (A*A*(B*B)).trace=3 ∧ (A*B*(A*B)).trace=0 := by decide

end OddBlockReturnOrderAuditTest
