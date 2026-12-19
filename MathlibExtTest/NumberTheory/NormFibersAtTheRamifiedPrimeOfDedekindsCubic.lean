/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NormFibersAtTheRamifiedPrimeOfDedekindsCubic

example :
    let R := ZMod (503 ^ 1)
    let B := R × QuadraticAlgebra R (-503) 0
    Nat.card {a : B // Algebra.norm R a = 0} = 505515 :=
  (MetaMathlibExt.norm_fibers_at_the_ramified_prime_of_dedekinds_cubic 1 (by decide) _
    AlgEquiv.refl).2.2.1.trans (by decide +kernel)
