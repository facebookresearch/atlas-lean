/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.PellInverseClosedForm
public import MathlibExt.NumberTheory.PellRotatedSquare
public import MathlibExt.NumberTheory.PellShiftedIntercepts
public import MathlibExt.NumberTheory.PellShiftedQuadrants
public import MathlibExt.NumberTheory.PellRotatedSquarePellShiftedNormBijOnIci
public import MathlibExt.NumberTheory.PellShiftedNormBeforeCrossing

/-!
# Integer solutions of the Pell equation in a closed rotated square region

Statements from Kun Yi Ong and Eddie Shahril Bin Ismail, *Integer Solutions of Pell Equation in
a Closed Rotated Square Region*, INTEGERS 25 (2025), Article A112.

For a positive nonsquare integer `D`, the fundamental solution `(α, β)` of `x² - D y² = 1` is
the coordinates of a Mathlib fundamental solution `a : Pell.Solution₁ D` (`Pell.IsFundamental a`,
which forces `0 < D` and `D` nonsquare), and `u_n + v_n √D = (α + β √D)^n` are the coordinates of
`a ^ n`. The real interpolations `u(x)` and `v(x)` of (1.3)-(1.4) are `pellU` and `pellV`; both
bases `α ± β √D` are positive, so real powers are used.
-/

namespace MetaMathlibExt

@[expose] public section

end

end MetaMathlibExt
