/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Ideal.ColonPrincipal

/-- Every ideal of a principal ideal ring contained in `(a)` is `(a)` times a colon. -/
example {R : Type*} [CommRing R] [IsPrincipalIdealRing R] (a : R) (I : Ideal R)
    (h : I ≤ Ideal.span {a}) :
    I = Ideal.span {a} * I.colon ((Ideal.span {a} : Ideal R) : Set R) :=
  Ideal.eq_mul_colon_of_le_of_isPrincipal ⟨a, rfl⟩ h

/-- The case `I = J`. -/
example {R : Type*} [CommRing R] (J : Ideal R) (hJ : J.IsPrincipal) :
    J = J * J.colon (J : Set R) :=
  Ideal.eq_mul_colon_of_le_of_isPrincipal hJ le_rfl
