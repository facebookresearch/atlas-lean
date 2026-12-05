/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHDerivedHomTransport
import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHFibrantReplacement

/-!
# Client: the pointed CGWH derived based mapping object as derived self-enriched Hom

The transport and the `S⁰`-Hom equation are exercised for the actual cofibrant replacement with
both the identity fibrant replacement and the horn small-object fibrant replacement, on original
pointed objects and maps.
-/

open CategoryTheory MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

namespace PointedCGWHDerivedHomTransportClient

open PointedCGWH DerivedTensorSource ChosenEnrichedHomLocalization
open EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)

/-- On original objects the transport for the identity fibrant replacement is the composite of
the based mapping object comparison and the inverse enriched value isomorphism. -/
example (X Y : PointedCGWH.{0, 0}) :
    ((derivedHomTransport cofibrantReplacement fibrantReplacement).hom.app
        (op ((π).obj X))).app ((π).obj Y) =
      (homComparison cofibrantReplacement fibrantReplacement X Y).hom ≫
        (valueIso cofibrantReplacement fibrantReplacement selfHomClassCompatibility X Y).inv :=
  derivedHomTransport_app _ _ X Y

/-- The `S⁰`-Hom equation for an original pointed map, identity fibrant replacement. -/
example {X Y : PointedCGWH.{0, 0}} (f : X ⟶ Y) :
    sphereZeroHomEquiv cofibrantReplacement fibrantReplacement ((π).obj X) ((π).obj Y)
          ((π).map f) ≫
        ((derivedHomTransport cofibrantReplacement fibrantReplacement).hom.app
          (op ((π).obj X))).app ((π).obj Y) =
      (π).map (MonoidalClosed.curry' f) ≫
        ((originalToDerived cofibrantReplacement fibrantReplacement
          selfHomClassCompatibility).app (op X)).app Y :=
  sphereZeroHomEquiv_transport _ _ X Y f

/-- The same equation for the horn small-object fibrant replacement. -/
example {X Y : PointedCGWH.{0, 0}} (f : X ⟶ Y) :
    sphereZeroHomEquiv cofibrantReplacement hornFibrantReplacement ((π).obj X) ((π).obj Y)
          ((π).map f) ≫
        ((derivedHomTransport cofibrantReplacement hornFibrantReplacement).hom.app
          (op ((π).obj X))).app ((π).obj Y) =
      (π).map (MonoidalClosed.curry' f) ≫
        ((originalToDerived cofibrantReplacement hornFibrantReplacement
          selfHomClassCompatibility).app (op X)).app Y :=
  sphereZeroHomEquiv_transport _ _ X Y f

/-- In the derived closed structure, the `S⁰`-Hom equivalence is the curry. -/
example (A Z : Ho) (f : A ⟶ Z) :
    letI : MonoidalCategory (Ho) := MonoidalHo.monoidalCategory cofibrantReplacement.{0, 0}
    letI : MonoidalClosed (Ho) :=
      MonoidalHo.monoidalClosed cofibrantReplacement.{0, 0} fibrantReplacement
    sphereZeroHomEquiv cofibrantReplacement fibrantReplacement A Z f = MonoidalClosed.curry' f :=
  sphereZeroHomEquiv_eq_curry' _ _ A Z f

/-- The `S⁰`-Hom equivalence is the derived tensor–Hom adjunct of the right unitor. -/
example (A Z : Ho) (f : A ⟶ Z) :
    sphereZeroHomEquiv cofibrantReplacement.{0, 0} fibrantReplacement A Z f =
      (DerivedTensorSourceAdjunction.adjunction cofibrantReplacement fibrantReplacement A).homEquiv
        _ Z ((derivedRightUnitor cofibrantReplacement).hom.app A ≫ f) := by
  rw [sphereZeroHomEquiv_apply, DerivedTensorSourceAdjunction.adjunction_homEquiv]

/-- The transport inverts back to the `S⁰`-Hom equivalence. -/
example {X Y : PointedCGWH.{0, 0}} (f : X ⟶ Y) :
    ((π).map (MonoidalClosed.curry' f) ≫
        ((originalToDerived cofibrantReplacement fibrantReplacement
          selfHomClassCompatibility).app (op X)).app Y) ≫
      ((derivedHomTransport cofibrantReplacement fibrantReplacement).inv.app
        (op ((π).obj X))).app ((π).obj Y) =
    sphereZeroHomEquiv cofibrantReplacement fibrantReplacement ((π).obj X) ((π).obj Y)
      ((π).map f) := by
  rw [← sphereZeroHomEquiv_transport, Category.assoc, ← NatTrans.comp_app, ← NatTrans.comp_app,
    Iso.hom_inv_id]
  simp

end PointedCGWHDerivedHomTransportClient
