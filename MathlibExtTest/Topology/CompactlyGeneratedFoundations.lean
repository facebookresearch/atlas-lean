/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano, Avocado
-/
module

import MathlibExt.Topology.Category.PointedCGWH.Basic
import MathlibExt.Topology.Category.CompactlyGenerated.QuotientProduct

/-!
# Clients of the native compactly generated foundations

These clients keep the probe and carrier universes independent and use the
selected product, compact-generation counit, internal Hom and quotient maps.
-/

open CategoryTheory CategoryTheory.Limits Topology MonoidalCategory

universe u v

noncomputable section

-- A point in the native CGWH space gives exactly a map from its actual terminal point.
example (X : CGWH.{u, v}) (x : X) :
    CGWH.pointHomEquiv X ((CGWH.pointHomEquiv X).symm x) = x :=
  (CGWH.pointHomEquiv X).apply_symm_apply x

example : IsTerminal CGWH.point.{u, v} :=
  CGWH.point_isTerminal

-- Pointed objects use the actual undercategory of that same point.
example (X : PointedCGWH.{u, v}) :
    PointedCGWH.pointedToCGWH.obj X = X.right :=
  rfl

example {X Y : CGWH.{u, v}} (f : X ≅ Y) :
    (CGWH.isoEquivHomeo (X := X) (Y := Y)).symm
      (CGWH.homeoOfIso f) = f :=
  (CGWH.isoEquivHomeo (X := X) (Y := Y)).symm_apply_apply f

-- The kification counit is the identity on the original underlying points.
example (X : TopCat.{v}) (x : X) :
    CompactlyGenerated.adj.{u, v}.counit.app X x = x :=
  CompactlyGenerated.adjCounit_apply.{v, u} X x

example {I : Type v} (X : I → CompactlyGenerated.{u, v}) :
    IsLimit (CompactlyGenerated.piFan X) :=
  CompactlyGenerated.piFanIsLimit X

example {I : Type v} (X : I → CompactlyGenerated.{u, v})
    (x : CompactlyGenerated.piObj X) :
    CompactlyGenerated.piComparisonToTop X x = x :=
  CompactlyGenerated.piComparisonToTop_apply X x

example {I : Type v} (X : I → CompactlyGenerated.{u, v}) :
    CompactlyGenerated.compactlyGeneratedToTop.map (CompactlyGenerated.piIsoPi X).hom ≫
        CompactlyGenerated.piComparisonToTop X =
      Limits.piComparison CompactlyGenerated.compactlyGeneratedToTop X ≫
        (TopCat.piIsoPi (fun i ↦ CompactlyGenerated.compactlyGeneratedToTop.obj (X i))).hom :=
  CompactlyGenerated.piComparisonToTop_generic_coherence X

-- The selected closed dictionary has the same tensor and the same compact-open right adjoint.
example (X : CompactlyGenerated.{u, v}) :
    tensorLeft X ⊣ CompactlyGenerated.internalHom X :=
  CompactlyGenerated.internalHomAdjunction X

example : MonoidalClosed CompactlyGenerated.{u, v} :=
  CompactlyGenerated.instMonoidalClosed

example (X Y : CompactlyGenerated.{u, v})
    (f : (CompactlyGenerated.internalHom X).obj Y) :
    CompactlyGenerated.internalHomToCompactOpen X Y f = f :=
  CompactlyGenerated.internalHomToCompactOpen_apply X Y f

example {X Y Z : CompactlyGenerated.{u, v}} (f : X ⊗ Y ⟶ Z) :
    CompactlyGenerated.uncurry (CompactlyGenerated.curry f) = f :=
  ((CompactlyGenerated.internalHomAdjunction X).homEquiv Y Z).symm_apply_apply f

example {X Y Z : CompactlyGenerated.{u, v}}
    (g : Y ⟶ (CompactlyGenerated.internalHom X).obj Z) :
    CompactlyGenerated.curry (CompactlyGenerated.uncurry g) = g :=
  ((CompactlyGenerated.internalHomAdjunction X).homEquiv Y Z).apply_symm_apply g

-- Both quotient hypotheses belong to the actual factor maps; their native tensor is quotient.
example {W X Y Z : CompactlyGenerated.{u, v}} (f : W ⟶ X) (g : Y ⟶ Z)
    (hf : IsQuotientMap (ConcreteCategory.hom f))
    (hg : IsQuotientMap (ConcreteCategory.hom g)) :
    IsQuotientMap (ConcreteCategory.hom (f ⊗ₘ g)) :=
  CompactlyGenerated.prodQuotientMap f g hf hg
