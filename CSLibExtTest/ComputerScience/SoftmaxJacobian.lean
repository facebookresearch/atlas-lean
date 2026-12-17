/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.SoftmaxJacobian
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul

/-!
# Softmax Jacobian tests

This module exercises `Cslib.MachineLearning.softmax_jacobian` on the concrete
non-degenerate instance `n = 3`, `z = ![0, 1, 2]`: it transfers the symmetry and
positive semidefiniteness conclusions to the Jacobian itself and checks a diagonal
and an off-diagonal entry of the Jacobian equation.

## Main results

* `CSLibExtTest.ComputerScience.SoftmaxJacobian.softmax_jacobian_isSymm_at_scores`
* `CSLibExtTest.ComputerScience.SoftmaxJacobian.softmax_jacobian_posSemidef_at_scores`
* `CSLibExtTest.ComputerScience.SoftmaxJacobian.softmax_jacobian_diag_entry`
* `CSLibExtTest.ComputerScience.SoftmaxJacobian.softmax_jacobian_offdiag_entry`
-/

namespace CSLibExtTest.ComputerScience.SoftmaxJacobian

theorem softmax_jacobian_isSymm_at_scores :
    (MetaMathlibExt.jacobianMatrix (Cslib.MachineLearning.softmax (ι := Fin 3)) ![0, 1, 2]).IsSymm := by
  have h := Cslib.MachineLearning.softmax_jacobian (show 2 ≤ 3 by decide) ![0, 1, 2]
  rw [h.1]
  exact h.2.1

theorem softmax_jacobian_posSemidef_at_scores :
    (MetaMathlibExt.jacobianMatrix (Cslib.MachineLearning.softmax (ι := Fin 3)) ![0, 1, 2]).PosSemidef := by
  have h := Cslib.MachineLearning.softmax_jacobian (show 2 ≤ 3 by decide) ![0, 1, 2]
  rw [h.1]
  exact h.2.2

theorem softmax_jacobian_diag_entry :
    MetaMathlibExt.jacobianMatrix (Cslib.MachineLearning.softmax (ι := Fin 3)) ![0, 1, 2] 0 0
      = Cslib.MachineLearning.softmax ![0, 1, 2] 0
        - Cslib.MachineLearning.softmax ![0, 1, 2] 0 * Cslib.MachineLearning.softmax ![0, 1, 2] 0 := by
  have h := Cslib.MachineLearning.softmax_jacobian (show 2 ≤ 3 by decide) ![0, 1, 2]
  have h00 := congrFun (congrFun h.1 0) 0
  rw [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply] at h00
  simpa using h00

theorem softmax_jacobian_offdiag_entry :
    MetaMathlibExt.jacobianMatrix (Cslib.MachineLearning.softmax (ι := Fin 3)) ![0, 1, 2] 0 1
      = 0 - Cslib.MachineLearning.softmax ![0, 1, 2] 0 * Cslib.MachineLearning.softmax ![0, 1, 2] 1 := by
  have h := Cslib.MachineLearning.softmax_jacobian (show 2 ≤ 3 by decide) ![0, 1, 2]
  have h01 := congrFun (congrFun h.1 0) 1
  rw [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply] at h01
  simpa using h01

end CSLibExtTest.ComputerScience.SoftmaxJacobian
