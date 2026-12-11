/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.ToLin
import MathlibExt.LinearAlgebra.Eigenspace.InvariantQuotient

open Module

namespace MathlibExtTest.LinearAlgebra.Eigenspace.InvariantQuotient

-- The resulting quotient basis diagonalizes the induced map, without requiring a complement of U.
example {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite ι]
    (T : End K V) (U : Submodule K V) (hU : U ≤ U.comap T) (b : Basis ι K V) (μ : ι → K)
    (hb : ∀ i, T.HasEigenvector (μ i) (b i)) :
    ∃ c : Basis (Fin (finrank K (V ⧸ U))) K (V ⧸ U),
      (LinearMap.toMatrix c c (U.mapQ U T hU)).IsDiag := by
  obtain ⟨c, ν, hc⟩ := T.exists_eigenbasis_mapQ U hU b μ hb
  refine ⟨c, fun i j hij ↦ ?_⟩
  simp [LinearMap.toMatrix_apply, (hc j).apply_eq_smul, hij]

end MathlibExtTest.LinearAlgebra.Eigenspace.InvariantQuotient
