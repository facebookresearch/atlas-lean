/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.ProjectiveSchemeFlat

/-! Tests for `MathlibExt.AlgebraicGeometry.EllipticCurve.ProjectiveSchemeFlat`. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

namespace ProjectiveSchemeFlatTest

#check @WeierstrassCurve.opensRange_affineChart_sup_opensRange_chartAtInfinity
#check @WeierstrassCurve.flat_projectiveSchemeToSpec
#check @WeierstrassCurve.locallyOfFinitePresentation_projectiveSchemeToSpec
#check @WeierstrassCurve.fibreIso
#check @WeierstrassCurve.fibreIso_hom_projectiveSchemeToSpec

/-- The curve `y² + y = x³ - x` over `ℤ`. -/
abbrev E : WeierstrassCurve ℤ := ⟨0, 0, 1, -1, 0⟩

/-- Its projective curve is flat and locally of finite presentation over `ℤ`. -/
example : Flat E.projectiveSchemeToSpec ∧ LocallyOfFinitePresentation E.projectiveSchemeToSpec :=
  ⟨inferInstance, inferInstance⟩

/-- Its generic fibre is the projective curve over the residue field of the zero ideal. -/
noncomputable example :
    pullback E.projectiveSchemeToSpec
        (Spec.map (CommRingCat.ofHom (algebraMap ℤ (⊥ : Ideal ℤ).ResidueField))) ≅
      (E.baseChange (⊥ : Ideal ℤ).ResidueField).ProjectiveScheme :=
  E.fibreIso ⊥

end ProjectiveSchemeFlatTest
