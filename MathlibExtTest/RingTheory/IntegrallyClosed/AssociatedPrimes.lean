/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.IntegrallyClosed.AssociatedPrimes

/-! Tests for `MathlibExt.RingTheory.IntegrallyClosed.AssociatedPrimes`. -/

namespace AssociatedPrimesHeightOneTest

#check @IsIntegrallyClosed.height_eq_one_of_mem_associatedPrimes

/-- Associated primes of a nonzero principal ideal in a noetherian normal domain have height at
most one. -/
example {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] {a : R}
    (ha : a ≠ 0) {P : Ideal R} (hP : P ∈ associatedPrimes R (R ⧸ Ideal.span {a})) :
    P.height ≤ 1 :=
  (IsIntegrallyClosed.height_eq_one_of_mem_associatedPrimes ha hP).le

end AssociatedPrimesHeightOneTest
