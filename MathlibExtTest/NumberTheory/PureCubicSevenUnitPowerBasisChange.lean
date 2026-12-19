/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PureCubicSevenUnitPowerBasisChange

open MetaMathlibExt

example {K : Type*} [Field K] [CharZero K] (t : K) (ht : t ^ 3 = 7) :
    Algebra.adjoin ℤ ({4 + 2*t + t^2} : Set K) = Algebra.adjoin ℤ {t} :=
  (pure_cubic_seven_unit_power_basis_change t ht).2.2.2
