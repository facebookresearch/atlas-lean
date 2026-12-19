/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AllTargetPassageTableInverse
import Mathlib.Tactic

/-! # Identifying a walk from all ordered hitting times

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48 and walk transition matrices, pp. 35–37. Vadhan defines finite-walk hitting times and transitions. The matrix inversion and recovery of the hidden stationary law from the full first-step table are proved here. -/

open MathlibExt.Probability.AllTargetPassageTableInverse
namespace AllTargetPassageTableInverseTest
-- The two-state alternating walk takes one step to hit the opposite state.
example : weights (!![0,1;1,0] : Matrix (Fin 2) (Fin 2) ℝ) 0 = 1 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]
  have square : H * H = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [H,Matrix.mul_apply,Fin.sum_univ_two]
  change (Matrix.mulVec H⁻¹ (fun _ ↦ (1 : ℝ))) 0 = 1
  rw [Matrix.inv_eq_left_inv square]
  norm_num [H,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
end AllTargetPassageTableInverseTest
