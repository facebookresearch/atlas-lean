/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.AlgebraicLogarithmicModel

/-! # Tests for the algebraic and logarithmic model functions -/

open WantedExt.Combinatorics.AlgebraicLogarithmicModelWanted

-- The model at a point of the slit plane, with the logarithmic factor away from the origin.
example (a b : ℂ) (w : {w : ℂ // 1 - w ∈ Complex.slitPlane}) (hw : w.val ≠ 0) :
    (algebraicLogarithmicModel a b).1 w = Complex.exp (-a * Complex.log (1 - w.val)) *
      Complex.exp (b * Complex.log (-Complex.log (1 - w.val) / w.val)) := by
  classical
  rw [(algebraicLogarithmicModel a b).2 w]
  simp [hw]

-- With `b = 0` the model is the purely algebraic factor `exp (-a * Log (1 - w))`.
example (a : ℂ) (w : {w : ℂ // 1 - w ∈ Complex.slitPlane}) :
    (algebraicLogarithmicModel a 0).1 w = Complex.exp (-a * Complex.log (1 - w.val)) := by
  rw [(algebraicLogarithmicModel a 0).2 w]
  simp

-- The model is `1` at the origin, where `H(0) = 1`.
example (a b : ℂ) :
    (algebraicLogarithmicModel a b).1 ⟨0, by simp [Complex.slitPlane]⟩ = 1 := by
  rw [(algebraicLogarithmicModel a b).2]
  simp
