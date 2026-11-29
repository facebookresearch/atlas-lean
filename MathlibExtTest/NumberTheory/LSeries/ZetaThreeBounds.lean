/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.ZetaThreeBounds

/-!
# Rational bounds on `ζ(3)`: API checks
-/

@[expose] public section

#check @riemannZeta_three_re_mem_Ioo
#check @riemannZeta_three_eq_ofReal_re

/-- `ζ(3) < 1.2021`. -/
example : (riemannZeta 3).re < 1.2021 := riemannZeta_three_re_mem_Ioo_decimal.2
