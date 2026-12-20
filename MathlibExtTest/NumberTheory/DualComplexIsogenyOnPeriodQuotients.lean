/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DualComplexIsogenyOnPeriodQuotients

#print axioms MathlibExt.NumberTheory.dual_complex_isogeny_on_period_quotients

open MathlibExt.NumberTheory in
example {A B : PeriodPair} (f : PeriodIsogeny A B) (x : ℂ ⧸ A.lattice.toAddSubgroup) :
    f.dual.onTorus (f.onTorus x) = f.degree • x :=
  (dual_complex_isogeny_on_period_quotients f f.dual).2.2.1 x
