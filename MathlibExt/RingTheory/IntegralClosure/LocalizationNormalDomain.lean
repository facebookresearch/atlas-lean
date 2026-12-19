/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# Localizations of a normal domain are normal rings

Let `R` be a normal domain, that is, an integrally closed domain, and `S` a multiplicatively closed
subset of `R` containing `1`. Then `S⁻¹R` is a normal ring: its local ring at each of its prime
ideals is a normal domain.

The local ring of `S⁻¹R` at a prime `P` is the localization of `R` at the prime `P ∩ R`
(`IsLocalization.isLocalization_atPrime_localization_atPrime`), whose complement consists of
nonzero elements of the domain `R`; such a localization is a domain
(`IsLocalization.isDomain_of_le_nonZeroDivisors`) and is integrally closed
(`isIntegrallyClosed_of_isLocalization`).

## Main results

* `Localization.isDomain_and_isIntegrallyClosed_atPrime`

## References

* The Stacks Project, Lemma 10.37.5 (Tag 00GY), https://stacks.math.columbia.edu/tag/00GY,
  and Definition 10.37.11 (Tag 00GV), https://stacks.math.columbia.edu/tag/00GV, for normal
  rings.
-/

@[expose] public section

namespace Localization

/-- **Localizations of a normal domain are normal rings.** Let `R` be an integrally closed domain
and `S` a submonoid of `R`. For every prime ideal `P` of `S⁻¹R` (`Localization S`), the local ring
`(S⁻¹R)_P` (`Localization.AtPrime P`) is an integrally closed domain.

Source: The Stacks Project, Lemma 10.37.5 (Tag 00GY), https://stacks.math.columbia.edu/tag/00GY;
the proof is derived here. -/
theorem isDomain_and_isIntegrallyClosed_atPrime {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (S : Submonoid R) (P : Ideal (Localization S)) [P.IsPrime] :
    IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P) := by
  have hle := (P.comap (algebraMap R (Localization S))).primeCompl_le_nonZeroDivisors
  exact ⟨IsLocalization.isDomain_of_le_nonZeroDivisors _ hle,
    isIntegrallyClosed_of_isLocalization _ _ hle⟩

end Localization
