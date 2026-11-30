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

/-- The dual-number point of a form `f` has `ε`-coefficient `f[m]` at `m ∈ 𝔪`. -/
example {k R : Type*} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]
    (hres : Function.Surjective (algebraMap k (ResidueField R)))
    (f : Module.Dual k (CotangentSpace R)) (m : maximalIdeal R) :
    ((dualCotangentSpaceEquivAlgHomDualNumber hres f).1 m).snd =
      f ((maximalIdeal R).toCotangent m) := by
  have := (dualCotangentSpaceEquivAlgHomDualNumber hres).left_inv f
  conv_rhs => rw [← this]
  exact (CotangentSpaceDualNumber.toDual_toCotangent hres _ _ m).symm

end CotangentSpaceDualNumberTest
