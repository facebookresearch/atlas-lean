/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CurvatureWordResonantDegrees
import Mathlib.Tactic

/-! # Resonance for polynomial curvature symbols

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan defines words from polynomial evaluations. The curvature readout and its exact bad-degree criterion are proved here. -/

namespace CurvatureWordResonantDegreesTest
open MathlibExt.InformationTheory.CurvatureWordResonantDegrees
example : curve (Polynomial.X ^ 3 + Polynomial.X : Polynomial ℚ) =
    curve (Polynomial.X ^ 3 - Polynomial.X) := by
  have h := (resonance (Polynomial.X^3 : Polynomial ℚ) (Polynomial.X^3) 3 (by decide)
    (Polynomial.isMonicOfDegree_X_pow ℚ 3) (Polynomial.isMonicOfDegree_X_pow ℚ 3)
    ({0, 1, 2, 3, 4, 5, 6} : Finset ℚ) (by decide)).2 1 (by decide) (by decide)
  simpa using h.2.2.2
end CurvatureWordResonantDegreesTest
