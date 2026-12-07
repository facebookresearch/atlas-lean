/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Smooth.RationalPointSepClosed

/-!
# Tests for rational points of smooth algebras over separably closed fields
-/

@[expose] public section

namespace MathlibExtTest.RingTheory.Smooth.RationalPointSepClosed

/-- A nonzero smooth algebra over an algebraically closed field has a rational point. -/
example (k A : Type) [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    [Nontrivial A] : Nonempty (A →ₐ[k] k) :=
  have := IsSepClosed.of_isAlgClosed k
  Algebra.Smooth.nonempty_algHom_of_isSepClosed k A

end MathlibExtTest.RingTheory.Smooth.RationalPointSepClosed
