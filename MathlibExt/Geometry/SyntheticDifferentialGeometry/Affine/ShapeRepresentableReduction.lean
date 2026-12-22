/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ReductionPresheaf

/-!
# Reduction of represented affine loci under infinitesimal shape

For an affine real locus with algebra `A`, the quotient `A ⟶ A_red` gives a morphism of
representables from the reduced locus to the original locus. Infinitesimal shape sends this
morphism to an isomorphism. At a test algebra `B` the forward map precomposes
`A_red ⟶ B_red` with `A ⟶ A_red`, and the inverse descends `A ⟶ B_red` through that quotient.
The comparison is natural in the represented locus. Both representables in the comparison
are evaluated on reduced test algebras.
-/

noncomputable section

@[expose] public section

open CategoryTheory Opposite CommAlgCat

namespace SyntheticDifferentialGeometry.Affine

universe w

/-- Infinitesimal shape identifies the representable of the reduced locus with that of the
original locus after shape. The forward arrow is shape applied to Yoneda of the opposite
nilradical quotient; the inverse at each reduced test algebra is `CommAlgCat.reductionLift`. -/
def shapeYonedaReductionIso (A : CommAlgCat.{0} ℝ) :
    infinitesimalShape.obj (uliftYoneda.{w}.obj (op ((reductionFunctor ℝ).obj A))) ≅
      infinitesimalShape.obj (uliftYoneda.{w}.obj (op A)) where
  hom := infinitesimalShape.map (uliftYoneda.{w}.map ((reductionUnit ℝ).app A).op)
  inv :=
    { app U := by
        letI : IsReduced (locusReduction.op.obj U).unop.unop :=
          isReduced_reduction U.unop.unop
        exact TypeCat.ofHom fun x ↦ ULift.up (reductionLift x.down.unop).op
      naturality U V f := by
        let : IsReduced (locusReduction.op.obj U).unop.unop := isReduced_reduction U.unop.unop
        let : IsReduced (locusReduction.op.obj V).unop.unop := isReduced_reduction V.unop.unop
        apply ConcreteCategory.hom_ext
        intro x
        apply ULift.ext
        apply Quiver.Hom.unop_inj
        change reductionLift (x.down.unop ≫ (reductionFunctor ℝ).map f.unop.unop) =
          reductionLift x.down.unop ≫ (reductionFunctor ℝ).map f.unop.unop
        apply (cancel_epi ((reductionUnit ℝ).app A)).mp
        simp only [← Category.assoc, reductionUnit_comp_lift] }
  hom_inv_id := by
    ext U x
    apply ULift.ext
    apply Quiver.Hom.unop_inj
    exact (reductionHomEquiv A ((reductionFunctor ℝ).obj U.unop.unop)).left_inv x.down.unop
  inv_hom_id := by
    ext U x
    apply ULift.ext
    apply Quiver.Hom.unop_inj
    exact (reductionHomEquiv A ((reductionFunctor ℝ).obj U.unop.unop)).right_inv x.down.unop

/-- The shaped Yoneda map of the opposite nilradical quotient is the forward comparison. -/
@[simp]
theorem shapeYonedaReductionIso_hom (A : CommAlgCat.{0} ℝ) :
    (shapeYonedaReductionIso.{w} A).hom =
      infinitesimalShape.map (uliftYoneda.{w}.map ((reductionUnit ℝ).app A).op) := rfl

/-- At a test algebra `B`, the forward comparison precomposes with the quotient of `A`. -/
theorem shapeYonedaReductionIso_hom_app_apply (A B : CommAlgCat.{0} ℝ)
    (f : (reductionFunctor ℝ).obj A ⟶ (reductionFunctor ℝ).obj B) :
    ((shapeYonedaReductionIso.{w} A).hom.app (op (op B)) (ULift.up f.op)).down.unop =
      (reductionUnit ℝ).app A ≫ f := rfl

/-- At a test algebra `B`, the inverse comparison is descent into `B_red` by `reductionLift`. -/
theorem shapeYonedaReductionIso_inv_app_apply (A B : CommAlgCat.{0} ℝ)
    (f : A ⟶ (reductionFunctor ℝ).obj B) :
    ((shapeYonedaReductionIso.{w} A).inv.app (op (op B)) (ULift.up f.op)).down.unop =
      reductionLift f := rfl

/-- The actual infinitesimal shape functor inverts the map of representables induced by the
opposite of the nilradical quotient. -/
theorem isIso_shapeMap_yoneda_reductionUnit (A : CommAlgCat.{0} ℝ) :
    IsIso (infinitesimalShape.map (uliftYoneda.{w}.map ((reductionUnit ℝ).app A).op)) :=
  (shapeYonedaReductionIso.{w} A).isIso_hom

/-- The comparison of the two shaped representables is natural in the represented affine
locus, using the opposite of the natural nilradical quotient. -/
def shapeYonedaReductionNatIso :
    locusReduction ⋙ uliftYoneda.{w} ⋙ infinitesimalShape ≅
      uliftYoneda.{w} ⋙ infinitesimalShape :=
  NatIso.ofComponents (fun X ↦ shapeYonedaReductionIso.{w} X.unop)
    (fun f ↦
      (Functor.whiskerRight (NatTrans.op (reductionUnit ℝ))
        (uliftYoneda.{w} ⋙ infinitesimalShape)).naturality f)

end SyntheticDifferentialGeometry.Affine
