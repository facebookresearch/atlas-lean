/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Artinian.LocalDecompositionFinitelyManyMaximal

/-!
# Tests for the local decomposition with finitely many maximal ideals

Under the hypotheses, the localization map is bijective and prime ideals are maximal; for a ring
whose Jacobson radical is zero the nilpotency hypothesis holds trivially.
-/

namespace MathlibExtTest.RingTheory.Artinian.LocalDecompositionFinitelyManyMaximal

open MetaMathlibExt

example (R : Type*) [CommRing R] [Finite (MaximalSpectrum R)]
    (hnil : ∀ x ∈ (⊥ : Ideal R).jacobson, IsNilpotent x) (p : Ideal R) [p.IsPrime] :
    p.IsMaximal :=
  (bijective_toPiLocalization_and_isMaximal_of_isPrime R hnil).2 p inferInstance

example (R : Type*) [CommRing R] [Finite (MaximalSpectrum R)]
    (hJ : (⊥ : Ideal R).jacobson = ⊥) :
    Function.Bijective (MaximalSpectrum.toPiLocalization R) :=
  (bijective_toPiLocalization_and_isMaximal_of_isPrime R fun x hx => by
    rw [hJ, Ideal.mem_bot] at hx
    exact hx ▸ IsNilpotent.zero).1

end MathlibExtTest.RingTheory.Artinian.LocalDecompositionFinitelyManyMaximal
