/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.IntegralClosure.LocalizationNormalDomain
import Mathlib.RingTheory.Polynomial.RationalRoot

/-- The local rings of a localization of `ℤ` at its prime ideals are integrally closed. -/
example (S : Submonoid ℤ) (P : Ideal (Localization S)) [P.IsPrime] :
    IsIntegrallyClosed (Localization.AtPrime P) :=
  (Localization.isDomain_and_isIntegrallyClosed_atPrime S P).2

/-- They are domains as well. -/
example {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (S : Submonoid R)
    (P : Ideal (Localization S)) [P.IsPrime] : IsDomain (Localization.AtPrime P) :=
  (Localization.isDomain_and_isIntegrallyClosed_atPrime S P).1
