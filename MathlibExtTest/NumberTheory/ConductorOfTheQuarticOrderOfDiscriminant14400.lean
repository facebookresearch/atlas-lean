/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConductorOfTheQuarticOrderOfDiscriminant14400

open QuadraticAlgebra MetaMathlibExt

example :
    let O := QuadraticAlgebra (QuadraticAlgebra ℤ 3 0) (-2) omega
    conductor ℤ (omega : O) = Ideal.span {omega} :=
  quartic_power_order_dyadic_conductor.1

example :
    let O := QuadraticAlgebra (QuadraticAlgebra ℤ 3 0) (-2) omega
    (Algebra.adjoin ℤ {(omega : O)}).toSubmodule.toAddSubgroup.index = 2 :=
  quartic_power_order_integral_basis.2.2.2.2.2.1
