/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.LocalCoefficientScalarFrames
public import MathlibExt.RingTheory.DiscreteValuationRing.LocalizationAway

/-!
# Uniformizer localization of the coefficient field

In the relative Fargues–Fontaine construction, passing from the ring of integers to the local
field inverts a uniformizer (Fargues–Scholze, *Geometrization of the local Langlands
correspondence*, arXiv:2102.13459v4, §§I.2 and II.1). The equivalence below fixes the given
embedding of every integral coefficient.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.LocalFieldUniformizer

open MathlibExt.AlgebraicGeometry.LocalWittCoefficientFields
open MathlibExt.AlgebraicGeometry.LocalCoefficientScalarFrames

/-- Inverting the chosen uniformizer recovers the coefficient field, by the identity on its
valuation ring. -/
def localFieldIntegers (p : ℕ) [Fact p.Prime] {E : MixedField p} (C : CoefficientData p E) :
    IntegerPresentation p C := by
  letI : IsLocalization.Away C.uniformizer E.field :=
    IsDiscreteValuationRing.isLocalization_away_of_irreducible E.field
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer C.uniformizer).mpr C.maximal)
  let e := Localization.algEquiv (Submonoid.powers C.uniformizer) E.field
  exact ⟨e.toRingEquiv, e.commutes⟩

end MathlibExt.AlgebraicGeometry.LocalFieldUniformizer
