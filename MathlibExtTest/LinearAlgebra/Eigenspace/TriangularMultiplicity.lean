/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Eigenspace.TriangularMultiplicity

namespace MathlibExtTest.LinearAlgebra.Eigenspace.TriangularMultiplicity

open Module LinearMap

private def J : Matrix (Fin 2) (Fin 2) ℚ := !![3, 1; 0, 3]

private theorem upper : J.IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [J] at *

private theorem diag (i : Fin 2) : J i i = 3 := by fin_cases i <;> rfl

-- A Jordan block has a repeated eigenvalue even though it is not diagonal.
example : finrank ℚ (End.maxGenEigenspace (J.toLin (Pi.basisFun ℚ _) (Pi.basisFun ℚ _)) 3) = 2 := by
  let b := Pi.basisFun ℚ (Fin 2)
  have h := finrank_maxGenEigenspace_eq_card_diagonal (J.toLin b b) b (by simpa using upper) 3
  simpa [diag] using h

-- A scalar absent from the diagonal has zero generalized multiplicity.
example : finrank ℚ (End.maxGenEigenspace (J.toLin (Pi.basisFun ℚ _) (Pi.basisFun ℚ _)) 0) = 0 := by
  let b := Pi.basisFun ℚ (Fin 2)
  have h := finrank_maxGenEigenspace_eq_card_diagonal (J.toLin b b) b (by simpa using upper) 0
  simpa [diag] using h

end MathlibExtTest.LinearAlgebra.Eigenspace.TriangularMultiplicity
