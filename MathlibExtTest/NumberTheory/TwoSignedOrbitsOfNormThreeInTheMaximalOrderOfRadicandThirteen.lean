/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoSignedOrbitsOfNormThreeInTheMaximalOrderOfRadicandThirteen

open MetaMathlibExt Ideal

example :
    span {(⟨3, 2⟩ : QuadraticAlgebra ℤ 3 1)} ≠ span {(⟨5, -2⟩ : QuadraticAlgebra ℤ 3 1)} :=
  two_signed_orbits_of_norm_three_in_the_maximal_order_of_radicand_thirteen.2.2.2.1
