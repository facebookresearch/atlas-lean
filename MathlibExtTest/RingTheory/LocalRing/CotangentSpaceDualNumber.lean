/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.LocalRing.CotangentSpaceDualNumber

/-! Tests for `MathlibExt.RingTheory.LocalRing.CotangentSpaceDualNumber`. -/

namespace CotangentSpaceDualNumberTest

open IsLocalRing

#check @dualCotangentSpaceEquivAlgHomDualNumber

/-- A dual-number point determines its form. -/
example {k R : Type*} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]
    (hres : Function.Surjective (algebraMap k (ResidueField R)))
    (f : Module.Dual k (CotangentSpace R)) :
    (dualCotangentSpaceEquivAlgHomDualNumber hres).symm
      (dualCotangentSpaceEquivAlgHomDualNumber hres f) = f :=
  Equiv.symm_apply_apply _ f

end CotangentSpaceDualNumberTest
