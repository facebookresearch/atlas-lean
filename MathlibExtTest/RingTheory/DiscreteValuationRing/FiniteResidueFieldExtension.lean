/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.DiscreteValuationRing.FiniteResidueFieldExtension

/-- The trivial extension: a discrete valuation ring with finite residue field, over itself. -/
example {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Finite (IsLocalRing.ResidueField O)] : Finite (IsLocalRing.ResidueField O) :=
  IsDiscreteValuationRing.finite_residueField_of_finiteDimensional (O' := O) (K' := FractionRing O)
    (FractionRing O) (IsFractionRing.injective O _) (by rw [Algebra.algebraMap_self, Ideal.comap_id])
