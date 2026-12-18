/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps

/-! Tests for the tilde comparison `classical_tilde_affine_pullback_source`. -/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps

noncomputable section

/-- The comparison exists for the inclusion `ℤ → ℚ`. -/
example : TildeAffinePullbackSource (CommRingCat.ofHom (Int.castRingHom ℚ)) :=
  classical_tilde_affine_pullback_source _ _ _

/-- Its isomorphism is the adjoint-uniqueness comparison of `AffineCoefficientModules`. -/
example (A B : CommRingCat) (f : A ⟶ B) :
    (classical_tilde_affine_pullback_source A B f).iso =
      MathlibExt.AlgebraicGeometry.AffineCoefficientModules.pullbackTildeIso f :=
  rfl

/-- On global sections, the pullback of a section `x` of `M~` is the unit image `1 ⊗ x`. -/
example (A B : CommRingCat) (f : A ⟶ B) (M : ModuleCat A) (x : M) :
    (tilde.isoTop ((ModuleCat.extendScalars f.hom).obj M)).inv.hom
      ((((classical_tilde_affine_pullback_source A B f).iso.hom.app M).app ⊤)
        ((globalPullbackUnit (Spec.map f) ((tilde.functor A).obj M))
          ((tilde.isoTop M).hom.hom x))) =
      (ModuleCat.ExtendRestrictScalarsAdj.Unit.map f.hom).hom x :=
  (classical_tilde_affine_pullback_source A B f).unit_eq M x

end
