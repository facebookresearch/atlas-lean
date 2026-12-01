/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Flat.FiberCriterion

/-!
# Tests for the fibrewise criterion of flatness for algebras
-/

@[expose] public section

namespace MathlibExtTest.RingTheory.Flat.FiberCriterion

/-- The fibrewise criterion of flatness: Noetherian `A` and `B` over `R`, with `B` flat over `R`
and flat maps of fibres, make `B` flat over `A`. -/
example {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra A B]
    [Algebra R B] [IsScalarTower R A B] [IsNoetherianRing A] [IsNoetherianRing B]
    [Module.Flat R B]
    (H : ∀ (p : Ideal R) [p.IsPrime], (Algebra.TensorProduct.map
      (AlgHom.id p.ResidueField p.ResidueField) (IsScalarTower.toAlgHom R A B)).toRingHom.Flat) :
    Module.Flat A B :=
  Module.flat_of_flat_of_flat_fiber H

end MathlibExtTest.RingTheory.Flat.FiberCriterion
