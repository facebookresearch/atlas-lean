/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Attention.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import MathlibExt.Analysis.Calculus.Jacobian

namespace Cslib.MachineLearning

/-- **Softmax Jacobian.** On `Fin n → ℝ` with `2 ≤ n`, the Jacobian matrix of
`Cslib.MachineLearning.softmax` at every `z` is symmetric positive semidefinite and
given by `diag(p) - p p^T` with `p = softmax z`: the Lean statement is
`MetaMathlibExt.jacobianMatrix softmax z = Matrix.diagonal p - Matrix.vecMulVec p p`
together with `IsSymm` and `PosSemidef` of the right-hand side.

Source: H. Kim, G. Papamakarios and A. Mnih, *The Lipschitz constant of self-attention*,
Proceedings of the 38th International Conference on Machine Learning (ICML 2021),
PMLR 139, 5562–5571, Appendix A (softmax Jacobian) and proof of Theorem 3.1,
https://proceedings.mlr.press/v139/kim21i.html. -/
public theorem_wanted softmax_jacobian {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℝ) :
    MetaMathlibExt.jacobianMatrix (Cslib.MachineLearning.softmax (ι := Fin n)) z
      = Matrix.diagonal (Cslib.MachineLearning.softmax z)
        - Matrix.vecMulVec (Cslib.MachineLearning.softmax z)
          (Cslib.MachineLearning.softmax z)
    ∧ (Matrix.diagonal (Cslib.MachineLearning.softmax z)
        - Matrix.vecMulVec (Cslib.MachineLearning.softmax z)
          (Cslib.MachineLearning.softmax z)).IsSymm
    ∧ (Matrix.diagonal (Cslib.MachineLearning.softmax z)
        - Matrix.vecMulVec (Cslib.MachineLearning.softmax z)
          (Cslib.MachineLearning.softmax z)).PosSemidef

end Cslib.MachineLearning
