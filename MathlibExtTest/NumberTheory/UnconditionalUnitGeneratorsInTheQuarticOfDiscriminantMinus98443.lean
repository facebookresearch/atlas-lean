/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.UnconditionalUnitGeneratorsInTheQuarticOfDiscriminantMinus98443

open Polynomial MetaMathlibExt

example : Irreducible (X ^ 4 - 2 * X ^ 2 + 3 * X - 7 : ℚ[X]) :=
  unit_generators_of_the_quartic_of_discriminant_minus98443.1

example :
    let f : ℚ[X] := X ^ 4 - 2 * X ^ 2 + 3 * X - 7
    let t := AdjoinRoot.root f
    Algebra.adjoin ℤ {t} = integralClosure ℤ (AdjoinRoot f) :=
  unit_generators_of_the_quartic_of_discriminant_minus98443.2.1
