/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.PureCubicIntegralClosure

open Polynomial Algebra

-- At radicand two the proof uses both original and translated Eisenstein polynomials.
example {K : Type*} [Field K] [Algebra ℚ K] (B : PowerBasis ℚ K)
    (h : minpoly ℤ B.gen = X ^ 3 - C 2) : integralClosure ℤ K = adjoin ℤ {B.gen} :=
  NumberField.pureCubic_integralClosure B (Int.prime_two.squarefree) (by decide) (by decide) h

#print axioms NumberField.pureCubic_integralClosure
