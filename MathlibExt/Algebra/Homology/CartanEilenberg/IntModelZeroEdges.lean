/-
Copyright (c) Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntHypercohomologyCoefficients
public import MathlibExt.Algebra.Homology.ResolutionProductTailComplexZeroEdge

/-!
# The ordinary zero-column edge in both model and coefficient variables

The actual chosen-total homology functor maps to the standard ordinary
degree-zero functor through the original grade, genuine infinity and native
second page. This is a natural transformation on the category of given CE
augmentation squares. Its coefficient square then gives the joint law for
an arbitrary model morphism and additive coefficient transformation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uC vC uD vD

namespace CochainComplex.SpecifiedCE

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasCountableProducts D]
  [LocallySmall.{vD} D] [WellPowered.{vD} D] [HasWidePullbacks.{vD} D]
  [HasCoproducts.{vD} D] (P : ObjectProperty (Models C))
  (F : C ⥤ D) [F.Additive]
  [∀ X : P.FullSubcategory, (F.op.mapBicomplexInt X.obj.resolution.bicomplex).HasTotal (.down ℤ)]

/-- The genuine total-H edge is a natural transformation to the STANDARD R0F(Hq) functor. -/
def zeroColumnModelEdge (q : ℤ) : hypercohomologyDegreeFunctor P F q ⟶
    ordinaryDegreeFunctor P F 0 q where
  app X := ResolutionProductTailCoefficient.zeroColumnTotalEdge (F := F)
      X.obj.resolution.bicomplex X.obj.resolution.vanishes q ≫
    (X.obj.resolution.secondFamilyPageTwoDerivedIso F 0 q).hom
  naturality X Y f := by
    change homologyMap (oppositeTotalMap (F.op.mapBicomplexIntFunctor.map (lift f.hom))) q ≫
        (ResolutionProductTailCoefficient.zeroColumnTotalEdge (F := F)
          Y.obj.resolution.bicomplex Y.obj.resolution.vanishes q ≫
            (Y.obj.resolution.secondFamilyPageTwoDerivedIso F 0 q).hom) = _
    simp only [Category.assoc]
    rw [ResolutionProductTailComplexMorphism.zeroColumnTotalEdge_complexMap_assoc
        F (lift f.hom) Y.obj.resolution.vanishes X.obj.resolution.vanishes q,
      CochainComplex.InjectiveCartanEilenbergResolutionInt.secondFamilyPageTwoDerivedIso_complexMap
        X.obj.resolution Y.obj.resolution ((complexFunctor C).map f.hom)
        (lift f.hom) (lift_augmentation f.hom) F 0 q]

variable {F} {G : C ⥤ D} [G.Additive]
  [∀ X : P.FullSubcategory, (G.op.mapBicomplexInt X.obj.resolution.bicomplex).HasTotal (.down ℤ)]

/-- The native edge retains the actual full coefficient map and standard derived coefficient map. -/
theorem zeroColumnModelEdge_coefficient (α : F ⟶ G) (q : ℤ) :
    hypercohomologyCoefficient P α q ≫ zeroColumnModelEdge P G q =
      zeroColumnModelEdge P F q ≫ ordinaryCoefficient P α 0 q := by
  apply NatTrans.ext
  funext X
  change homologyMap (ResolutionProductTailCoefficient.totalMap X.obj.resolution.bicomplex α) q ≫
      (ResolutionProductTailCoefficient.zeroColumnTotalEdge (F := G)
        X.obj.resolution.bicomplex X.obj.resolution.vanishes q ≫
          (X.obj.resolution.secondFamilyPageTwoDerivedIso G 0 q).hom) = _
  simp only [Category.assoc]
  rw [ResolutionProductTailCoefficient.zeroColumnTotalEdge_naturality_assoc
      X.obj.resolution.bicomplex X.obj.resolution.vanishes α q,
    CochainComplex.InjectiveCartanEilenbergResolutionInt.secondFamilyPageTwoDerivedIso_naturality
      X.obj.resolution α 0 q]

/-- An actual model morphism and coefficient transformation satisfy
the joint STANDARD edge square. -/
theorem zeroColumnModelEdge_both (α : F ⟶ G) (q : ℤ) {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    ((hypercohomologyDegreeFunctor P F q).map f ≫ (hypercohomologyCoefficient P α q).app Y) ≫
        (zeroColumnModelEdge P G q).app Y =
      (zeroColumnModelEdge P F q).app X ≫ (ordinaryDegreeFunctor P F 0 q).map f ≫
        (ordinaryCoefficient P α 0 q).app Y := by
  have h := congrArg (fun η => η.app Y) (zeroColumnModelEdge_coefficient P α q)
  simp only [NatTrans.comp_app] at h
  rw [Category.assoc, h, ← Category.assoc, (zeroColumnModelEdge P F q).naturality f, Category.assoc]

end CochainComplex.SpecifiedCE
