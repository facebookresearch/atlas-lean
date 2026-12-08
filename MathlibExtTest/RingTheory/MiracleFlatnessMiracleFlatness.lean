/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.MiracleFlatnessMiracleFlatness
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Consequences of local miracle flatness

For a local homomorphism from a regular local ring `R` to a Cohen–Macaulay Noetherian local
ring `S` that satisfies the dimension formula, miracle flatness and faithful flatness of local
flat maps show that the algebra map is injective and that `comap (map I) = I` for every ideal
`I` of `R`.

## References

* The Stacks Project, Algebra, Lemma 00R4 (miracle flatness).
  https://stacks.math.columbia.edu/tag/00R4
-/

@[expose] public section

namespace MathlibExtTest.RingTheory.MiracleFlatnessMiracleFlatness

example (R S : Type*) [CommRing R] [CommRing S]
    [IsRegularLocalRing R] [IsNoetherianRing S] [IsLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)]
    (hCM : (IsLocalRing.depth (ModuleCat.of S S) : WithBot ℕ∞) = ringKrullDim S)
    (hDim : ringKrullDim S = ringKrullDim R +
      ringKrullDim (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S))) :
    Function.Injective (algebraMap R S) := by
  let := MathlibExt.RingTheory.MiracleFlatnessMiracleFlatness.miracleFlatness R S hCM hDim
  let := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := R) (B := S)
  exact FaithfulSMul.algebraMap_injective R S

example (R S : Type*) [CommRing R] [CommRing S]
    [IsRegularLocalRing R] [IsNoetherianRing S] [IsLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)]
    (hCM : (IsLocalRing.depth (ModuleCat.of S S) : WithBot ℕ∞) = ringKrullDim S)
    (hDim : ringKrullDim S = ringKrullDim R +
      ringKrullDim (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S))) (I : Ideal R) :
    (I.map (algebraMap R S)).comap (algebraMap R S) = I := by
  let := MathlibExt.RingTheory.MiracleFlatnessMiracleFlatness.miracleFlatness R S hCM hDim
  let := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := R) (B := S)
  exact Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) I

end MathlibExtTest.RingTheory.MiracleFlatnessMiracleFlatness
