/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.RealRational

/-! # Tests of the pair and its relative one-dimensional classes -/

open AlgebraicTopology CategoryTheory Limits AddCommGrpCat

-- The map of the pair really is the rational embedding, not a discrete replacement.
example (q : ℚ) : realRationalPair.map q = (q : ℝ) := rfl

-- Two different rational endpoints give independent coordinates.
example (p q : {r : ℚ // r ≠ 0}) (hpq : p ≠ q) :
    realRationalRelativeH1Basis.repr (realRationalRelativeH1Basis p) q = 0 := by
  simp [Ne.symm hpq]

-- The sign at zero is negative even when the other endpoint is negative.
example :
    ((TopCat.of ℚ).singularHomology₀Iso (of ℤ)).hom
        (((relativeSingularBoundary _ (of ℤ) 0).app realRationalPair)
          (realRationalRelativeH1Basis ⟨-1, by norm_num⟩)) =
      Sigma.ι (fun _ : ZerothHomotopy ℚ => of ℤ) (.mk (-1 : ℚ)) (1 : ℤ) -
        Sigma.ι (fun _ : ZerothHomotopy ℚ => of ℤ) (.mk (0 : ℚ)) (1 : ℤ) :=
  realRationalRelativeH1Basis_boundary _
