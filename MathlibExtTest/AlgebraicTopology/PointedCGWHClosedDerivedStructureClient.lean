/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHDerivedHomTransport
import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHFibrantReplacement
import MathlibExt.AlgebraicTopology.ModelCategory.GeneratedReplacementDataRecords
import MathlibExt.AlgebraicTopology.ModelCategory.DerivedAdjunctionCoherence

/-!
# Client: the closed derived structure of pointed CGWH spaces and its generated owners

The represented tensor–Hom bijections of the closed derived structure use the generated stack's
ordinary homotopy-class Hom equivalence, and agree with the generated derived adjunction's
`originalHomEquiv` on generated replacement records. The native pointed generated replacement
data has exactly the native replacement records. For the derived closed structure of pointed
CGWH spaces, the `S⁰`-Hom equivalence is the curry, is computed by the represented Q/R Hom
bijection on projected spaces, is natural in both variables, and at a cofibrant source lands in
the projected ordinary based mapping object.
-/

open CategoryTheory CategoryTheory.Limits MorphismProperty HomotopicalAlgebra Opposite
open MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

universe u v uC vC

noncomputable section

namespace PointedCGWHClosedDerivedStructureClient

section Identities

variable {C : Type uC} [Category.{vC} C] [ModelCategory C]

/-- The ordinary Hom equivalence of the closed structure is the generated stack's replacement-free
homotopy-class equivalence; on an original map it is the projected original adjunct. -/
example {L R : C ⥤ C} (adj : L ⊣ R) [adj.IsQuillenAdjunction] (A B : C) [IsCofibrant A]
    [IsFibrant B] (f : L.obj A ⟶ B) :
    QuillenOrdinaryHoHom.homEquiv adj A B ((MorphismProperty.Q (weakEquivalences C)).map f) =
      (MorphismProperty.Q (weakEquivalences C)).map (adj.homEquiv A B f) :=
  QuillenOrdinaryHoHom.homEquiv_map adj A B f

variable [MonoidalCategory C] [DerivedTensorSource.TensorCriteria C] [SymmetricCategory C]
  [MonoidalClosed C] [IsClosedSymmetricMonoidalModelCategory C]

/-- On the records of generated replacement data, the represented ordinary bijection of the
closed structure is the generated derived adjunction's `originalHomEquiv` for the internal-Hom
adjunction of the replaced first variable. -/
example (d d' : GeneratedFunctorialReplacements.Data (C := C)) (X Y Z : C) :
    let _ : IsCofibrant (d.Q.obj X) := d.q_cofibrant X
    let _ : (ihom.adjunction (d.Q.obj X)).IsQuillenAdjunction :=
      (inferInstance : IsClosedSymmetricMonoidalModelCategory C)
        |>.toMonoidalPushoutProductAxiom |>.ihomAdjunction_isQuillenAdjunction _
    DerivedTensorSourceAdjunctionSource.originalHomEquiv d.toCofibrantReplacementData
        d'.toFibrantReplacementData X Y Z =
      DerivedAdjunctionCoherence.originalHomEquiv (ihom.adjunction (d.Q.obj X)) d d' Y Z :=
  rfl

end Identities

section NativeRecords

/-- The generated replacement data of pointed CGWH spaces from the two native small-object
factorizations. -/
abbrev pointedData : GeneratedFunctorialReplacements.Data (C := PointedCGWH.{u, v}) :=
  GeneratedFunctorialReplacements.replacementsOfFactors PointedCGWH.cofibrantFactorizationData
    PointedCGWH.fibrantFactorizationData

/-- Its cofibrant record is the native cofibrant replacement. -/
example : pointedData.{u, v}.toCofibrantReplacementData = PointedCGWH.cofibrantReplacement :=
  rfl

/-- Its fibrant record is the native horn small-object fibrant replacement. -/
example : pointedData.{u, v}.toFibrantReplacementData = PointedCGWH.hornFibrantReplacement :=
  rfl

end NativeRecords

section SphereZero

open PointedCGWH DerivedTensorSource

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)

/-- The derived internal Hom of the closed structure is the derived based mapping object. -/
example (A : Ho) :
    letI : MonoidalCategory (Ho) := MonoidalHo.monoidalCategory cofibrantReplacement.{u, v}
    letI : MonoidalClosed (Ho) := MonoidalHo.monoidalClosed cofibrantReplacement fibrantReplacement
    ihom A = (derivedInternalHom cofibrantReplacement fibrantReplacement).obj (op A) :=
  MonoidalHo.ihom_eq _ _ A

/-- For the derived closed structure the `S⁰`-Hom equivalence is the curry. -/
example (A Z : Ho) (f : A ⟶ Z) :
    letI : MonoidalCategory (Ho) := MonoidalHo.monoidalCategory cofibrantReplacement.{u, v}
    letI : MonoidalClosed (Ho) := MonoidalHo.monoidalClosed cofibrantReplacement fibrantReplacement
    sphereZeroHomEquiv cofibrantReplacement fibrantReplacement A Z f = MonoidalClosed.curry' f :=
  sphereZeroHomEquiv_eq_curry' _ _ A Z f

/-- On projected pointed spaces the bijection is the represented Q/R Hom bijection. -/
example (X Z : PointedCGWH.{u, v}) (f : (π).obj X ⟶ (π).obj Z) :
    sphereZeroHomEquiv cofibrantReplacement fibrantReplacement ((π).obj X) ((π).obj Z) f =
      DerivedTensorSourceAdjunctionSource.representedHomEquiv cofibrantReplacement
        fibrantReplacement X (𝟙_ PointedCGWH.{u, v}) Z
        ((derivedRightUnitor cofibrantReplacement).hom.app ((π).obj X) ≫ f) := by
  rw [sphereZeroHomEquiv_apply]
  rfl

/-- The bijection is natural in the target. -/
example (A : Ho) {Z Z' : Ho} (f : A ⟶ Z) (g : Z ⟶ Z') :
    sphereZeroHomEquiv cofibrantReplacement.{u, v} fibrantReplacement A Z' (f ≫ g) =
      sphereZeroHomEquiv cofibrantReplacement fibrantReplacement A Z f ≫
        ((derivedInternalHom cofibrantReplacement fibrantReplacement).obj (op A)).map g := by
  rw [sphereZeroHomEquiv_apply, sphereZeroHomEquiv_apply, ← Category.assoc]
  exact DerivedTensorSourceAdjunction.homEquiv_naturality_target _ _ A _ g _

/-- The bijection is natural in the source, through the contravariant action of the derived
based mapping object. -/
example {A A' : Ho} (a : A ⟶ A') (Z : Ho) (f : A' ⟶ Z) :
    sphereZeroHomEquiv cofibrantReplacement.{u, v} fibrantReplacement A Z (a ≫ f) =
      sphereZeroHomEquiv cofibrantReplacement fibrantReplacement A' Z f ≫
        ((derivedInternalHom cofibrantReplacement fibrantReplacement).map a.op).app Z := by
  rw [sphereZeroHomEquiv_apply, sphereZeroHomEquiv_apply,
    ← DerivedTensorSourceAdjunction.homEquiv_naturality_parameter]
  congr 1
  have h := (derivedRightUnitor cofibrantReplacement.{u, v}).hom.naturality a
  dsimp at h ⊢
  rw [← Category.assoc, ← Category.assoc, h]

/-- At a cofibrant pointed source, homotopy classes `πX ⟶ πY` are maps from `πS⁰` into the
projected ordinary based mapping object. -/
example (X Y : PointedCGWH.{u, v}) [IsCofibrant X] :
    ((π).obj X ⟶ (π).obj Y) ≃ ((π).obj (𝟙_ PointedCGWH.{u, v}) ⟶ (π).obj ((ihom X).obj Y)) :=
  let _ : IsFibrant Y := PointedCGWH.modelCategory.allObjectsFibrant Y
  (sphereZeroHomEquiv cofibrantReplacement fibrantReplacement ((π).obj X) ((π).obj Y)).trans
    (Iso.homCongr (Iso.refl _) (cofibrantFibrantHomComparison cofibrantReplacement
      fibrantReplacement X Y))

end SphereZero

end PointedCGWHClosedDerivedStructureClient

end
