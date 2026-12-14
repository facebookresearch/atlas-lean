/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReversalLagTailDivisor
import Mathlib.Tactic

/-! # Divisor structure of the reversal-symmetry lag tail

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan studies walks by applying their transition matrices. The arithmetic structure of reversible observation lags for possibly singular tables is local. -/

namespace ReversalLagTailDivisorTest
open Matrix

-- A nonsymmetric one-step table can pass every lag from two onwards.
example : let A : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;0,0]
    ¬A.IsHermitian ∧ (A^2).IsHermitian := by
  intro A; constructor
  · intro h; have e := h.apply 0 1; norm_num [A] at e
  · apply Matrix.IsHermitian.ext; intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A,pow_two,mul_apply,Fin.sum_univ_succ]

end ReversalLagTailDivisorTest
