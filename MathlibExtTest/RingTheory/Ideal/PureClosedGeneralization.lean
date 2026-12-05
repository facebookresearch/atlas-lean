/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Ideal.PureClosedGeneralization

/-!
# Tests for pure ideals and closed subsets closed under generalization
-/

@[expose] public section

namespace MathlibExtTest.RingTheory.Ideal.PureClosedGeneralization

open PrimeSpectrum

/-- Every closed subset closed under generalization is the vanishing locus of a pure ideal. -/
example {R : Type} [CommRing R] (Z : Set (PrimeSpectrum R)) (hZ : IsClosed Z)
    (hg : StableUnderGeneralization Z) :
    ∃ I : Ideal R, I.Pure ∧ zeroLocus (I : Set R) = Z :=
  bijOn_zeroLocus_pure.surjOn ⟨hZ, hg⟩

end MathlibExtTest.RingTheory.Ideal.PureClosedGeneralization
