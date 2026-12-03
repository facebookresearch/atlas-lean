/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.LocalRing.CotangentSpaceKaehler

/-! Tests for `MathlibExt.RingTheory.LocalRing.CotangentSpaceKaehler`. -/

namespace CotangentSpaceKaehlerTest

open IsLocalRing KaehlerDifferential TensorProduct

#check @cotangentSpaceEquivTensorKaehler
#check @finrank_cotangentSpace_eq_finrank_tensorKaehler

/-- The equivalence sends the class of `m ∈ 𝔪` to `1 ⊗ dm`. -/
example {k R : Type*} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]
    (hres : Function.Surjective (algebraMap k (ResidueField R))) (m : maximalIdeal R) :
    cotangentSpaceEquivTensorKaehler hres ((maximalIdeal R).toCotangent m) =
      1 ⊗ₜ D k R (m : R) :=
  cotangentSpaceEquivTensorKaehler_toCotangent hres m

end CotangentSpaceKaehlerTest
