/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Minpoly.InvariantExtension

open Module Polynomial

namespace MathlibExtTest.LinearAlgebra.Minpoly.InvariantExtension

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (T : End K V) (U : Submodule K V) (hU : U ≤ U.comap T)

-- Annihilators need not be minimal: their product still annihilates the whole operator.
example {p q : K[X]} (hp : aeval (T.restrict hU) p = 0) (hq : aeval (U.mapQ U T hU) q = 0) :
    aeval T (p * q) = 0 := by
  obtain ⟨r, hr⟩ := (T.minpoly_dvd_minpoly_restrict_mul_minpoly_mapQ U hU).trans
    (mul_dvd_mul (minpoly.dvd K _ hp) (minpoly.dvd K _ hq))
  rw [hr, map_mul, minpoly.aeval, zero_mul]

-- If both pieces have the same linear minimal polynomial, its square suffices, with no splitting.
example (a : K) (h₁ : minpoly K (T.restrict hU) = X - C a)
    (h₂ : minpoly K (U.mapQ U T hU) = X - C a) : minpoly K T ∣ (X - C a) ^ 2 := by
  simpa only [h₁, h₂, pow_two] using T.minpoly_dvd_minpoly_restrict_mul_minpoly_mapQ U hU

end MathlibExtTest.LinearAlgebra.Minpoly.InvariantExtension
