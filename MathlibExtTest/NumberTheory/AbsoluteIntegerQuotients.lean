/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AbsoluteIntegerQuotients

open MetaMathlibExt

example (I : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) [I.IsMaximal] :
    Infinite ((integralClosure ℤ (AlgebraicClosure ℚ)) ⧸ I) :=
  infinite_quotient_absolute_algebraic_integers I (Ideal.IsPrime.ne_top inferInstance)
