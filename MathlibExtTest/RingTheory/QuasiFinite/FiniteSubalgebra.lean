/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.QuasiFinite.FiniteSubalgebra

/-!
# Tests for the finite subalgebra adapted to finitely many quasi-finite primes
-/

@[expose] public section

namespace MathlibExtTest.RingTheory.QuasiFinite.FiniteSubalgebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- For a finitely generated quasi-finite algebra, one finite subalgebra serves any finite set of
primes. -/
example [Algebra.FiniteType R S] [Algebra.QuasiFinite R S] (s : Finset (PrimeSpectrum S)) :
    ∃ S' : Subalgebra R S, Module.Finite R S' ∧ ∀ q ∈ s, ∃ r : S', (r : S) ∉ q.asIdeal ∧
      Function.Bijective (Localization.awayMap S'.val.toRingHom r) :=
  Algebra.exists_finite_subalgebra_forall_awayMap_val_bijective s fun q _ =>
    inferInstanceAs (Algebra.QuasiFinite R (Localization.AtPrime q.asIdeal))

/-- Localization away from an element preserves the injectivity of the inclusion of a
subalgebra. -/
example (T : Subalgebra R S) (r : T) :
    Function.Injective (Localization.awayMap T.val.toRingHom r) :=
  Localization.awayMap_injective_of_injective Subtype.val_injective r

end MathlibExtTest.RingTheory.QuasiFinite.FiniteSubalgebra
