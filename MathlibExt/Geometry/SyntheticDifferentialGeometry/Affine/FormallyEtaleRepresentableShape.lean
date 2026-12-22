/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Etale.Basic
public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ReductionPresheaf

/-!
# Formally étale representables at nilpotent test stages

For the affine presheaf represented by a formally étale real algebra, the shape
unit is bijective at any test algebra whose nilradical is a nilpotent ideal.
The inverse reconstructs a section by formally smooth lifting along the actual
nilradical quotient; formal unramifiedness gives uniqueness. This inverse is
natural for maps between test algebras with nilpotent nilradicals.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite CommAlgCat

namespace SyntheticDifferentialGeometry.Affine

universe w

variable (A : CommAlgCat.{0} ℝ)

/-- For the actual affine representable, the component of the shape unit acts by
postcomposition with the nilradical quotient of the test algebra. -/
theorem shapeUnit_yoneda_app_apply (B : CommAlgCat.{0} ℝ) (f : A ⟶ B) :
    ((shapeUnit.app (uliftYoneda.{w}.obj (op A))).app (op (op B)) (ULift.up f.op)).down.unop =
      f ≫ (reductionUnit ℝ).app B := rfl

/-- At a test algebra with nilpotent nilradical the shape unit on a formally étale
representable has an inverse, given by the native formally smooth lift. -/
def formallyEtaleShapeUnitEquiv [Algebra.FormallyEtale ℝ A] (B : CommAlgCat.{0} ℝ)
    (hB : IsNilpotent (nilradical B)) :
    (uliftYoneda.{w}.obj (op A)).obj (op (op B)) ≃
      (infinitesimalShape.obj (uliftYoneda.{w}.obj (op A))).obj (op (op B)) where
  toFun := (shapeUnit.app (uliftYoneda.{w}.obj (op A))).app (op (op B))
  invFun y := ULift.up (ofHom (Algebra.FormallySmooth.lift (nilradical B) hB y.down.unop.hom)).op
  left_inv x := by
    apply ULift.ext
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    let q := Ideal.Quotient.mkₐ ℝ (nilradical B)
    let f := x.down.unop.hom
    change Algebra.FormallySmooth.lift (nilradical B) hB (q.comp f) = f
    exact Algebra.FormallyUnramified.lift_unique (nilradical B) hB _ _
      (Algebra.FormallySmooth.comp_lift (nilradical B) hB (q.comp f))
  right_inv y := by
    apply ULift.ext
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    exact Algebra.FormallySmooth.comp_lift (nilradical B) hB y.down.unop.hom

/-- The forward function of the equivalence is exactly the given shape-unit component. -/
theorem formallyEtaleShapeUnitEquiv_apply [Algebra.FormallyEtale ℝ A] (B : CommAlgCat.{0} ℝ)
    (hB : IsNilpotent (nilradical B)) (x : (uliftYoneda.{w}.obj (op A)).obj (op (op B))) :
    formallyEtaleShapeUnitEquiv A B hB x =
      (shapeUnit.app (uliftYoneda.{w}.obj (op A))).app (op (op B)) x := rfl

/-- Reconstructing a reduced generalized element recovers the specified formally smooth
lift of its algebra map. -/
theorem formallyEtaleShapeUnitEquiv_symm_hom [Algebra.FormallyEtale ℝ A]
    (B : CommAlgCat.{0} ℝ) (hB : IsNilpotent (nilradical B))
    (y : (infinitesimalShape.obj (uliftYoneda.{w}.obj (op A))).obj (op (op B))) :
    ((formallyEtaleShapeUnitEquiv A B hB).symm y).down.unop.hom =
      Algebra.FormallySmooth.lift (nilradical B) hB y.down.unop.hom := rfl

/-- The actual affine shape unit is bijective at each such test algebra. -/
theorem bijective_shapeUnit_yoneda_app_of_formallyEtale [Algebra.FormallyEtale ℝ A]
    (B : CommAlgCat.{0} ℝ) (hB : IsNilpotent (nilradical B)) :
    Function.Bijective ((shapeUnit.app (uliftYoneda.{w}.obj (op A))).app (op (op B))) :=
  (formallyEtaleShapeUnitEquiv.{w} A B hB).bijective

/-- The reconstructed lift is natural along every test-algebra map for which both
nilradical ideals are nilpotent. -/
theorem formallyEtaleShapeUnitEquiv_symm_natural [Algebra.FormallyEtale ℝ A]
    {B C : CommAlgCat.{0} ℝ} (f : B ⟶ C) (hB : IsNilpotent (nilradical B))
    (hC : IsNilpotent (nilradical C))
    (y : (infinitesimalShape.obj (uliftYoneda.{w}.obj (op A))).obj (op (op B))) :
    (uliftYoneda.{w}.obj (op A)).map f.op.op ((formallyEtaleShapeUnitEquiv A B hB).symm y) =
      (formallyEtaleShapeUnitEquiv A C hC).symm
        ((infinitesimalShape.obj (uliftYoneda.{w}.obj (op A))).map f.op.op y) := by
  let Y := uliftYoneda.{w}.obj (op A)
  let eB := formallyEtaleShapeUnitEquiv.{w} A B hB
  let eC := formallyEtaleShapeUnitEquiv.{w} A C hC
  apply eC.injective
  rw [Equiv.apply_symm_apply]
  have h := (shapeUnit.app Y).naturality_apply f.op.op (eB.symm y)
  exact h.trans (congrArg (fun z ↦ (infinitesimalShape.obj Y).map f.op.op z)
    (eB.apply_symm_apply y))

end SyntheticDifferentialGeometry.Affine
