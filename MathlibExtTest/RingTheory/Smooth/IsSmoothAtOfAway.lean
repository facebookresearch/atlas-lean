/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Smooth.IsSmoothAtOfAway

/-! Tests for `MathlibExt.RingTheory.Smooth.IsSmoothAtOfAway`. -/

namespace IsSmoothAtOfAwayTest

#check @Algebra.isSmoothAt_of_formallySmooth_localizationAway

/-- A smooth basic open gives smoothness at its primes. -/
example {R B : Type} [CommRing R] [CommRing B] [Algebra R B] (s : B)
    [Algebra.Smooth R (Localization.Away s)] (q : Ideal B) [q.IsPrime] (hs : s ∉ q) :
    Algebra.IsSmoothAt R q :=
  Algebra.isSmoothAt_of_formallySmooth_localizationAway s q hs

end IsSmoothAtOfAwayTest
