/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceClosedStructure
public import MathlibExt.AlgebraicTopology.ModelCategory.EnrichedReplacementChoiceNaturality
public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHReplacements
public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.PointedCGWHSelfEnrichment

/-!
# The derived based mapping object of pointed CGWH spaces as a derived self-enriched Hom

For `PointedCGWH = Under CGWH.point` and any cofibrant and fibrant replacement records `q`, `r`,
the derived based mapping object of the derived smash product and the derived Hom of the
self-enrichment are localizations of the same raw bifunctor `(X, Y) ↦ π(QX ⟹ RY)`; on maps the
self-enriched whiskerings are precomposition and postcomposition of based internal Homs. The
resulting isomorphism `derivedHomTransport q r` has the two original coordinate isomorphisms as
components on original objects.

The `S⁰`-Hom equivalence sends `f : A ⟶ Z` in the pointed homotopy category to the derived
tensor–Hom adjunct of `ρ_A ≫ f`; for the derived closed structure it is the curry of `f`. For an
original pointed map `f : X ⟶ Y`, transported to the derived self-enriched Hom, it is the
projected point-set curry `π(curry' f)` followed by the map from the original based mapping
object.

Source: Hovey, *Model Categories*, Theorem 4.3.2; Kelly, *Basic Concepts of Enriched Category
Theory*, Section 1.6.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits MorphismProperty HomotopicalAlgebra Opposite
open MonoidalCategory
open scoped MonoidalCategory MonoidalClosed CGWH.modelCategory

namespace PointedCGWH

open DerivedTensorSource ChosenEnrichedHomLocalization EnrichedReplacementChoiceNaturality

local notation "π" => MorphismProperty.Q (weakEquivalences PointedCGWH)
local notation "Ho" => MorphismProperty.Localization (weakEquivalences PointedCGWH)

variable (q : CofibrantReplacementData (C := PointedCGWH.{u, v}))
  (r : FibrantReplacementData (C := PointedCGWH.{u, v}))

/-- The two raw bifunctors coincide on objects; on maps the self-enriched whiskerings are the
internal-Hom precomposition and postcomposition maps. -/
def derivedHomRawIso :
    rawHom q r ≅ ChosenEnrichedHomLocalization.raw (V := PointedCGWH.{u, v}) q r :=
  NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {Y Y'} g ↦ by
      change (π).map ((ihom (q.Q.obj X.unop)).map (r.R.map g)) ≫ 𝟙 _ =
        𝟙 _ ≫ (π).map (eHomWhiskerLeft PointedCGWH.{u, v} (q.Q.obj X.unop) (r.R.map g))
      rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft, Category.comp_id,
        Category.id_comp]))
    (fun {X X'} f ↦ by
      ext Y
      change (π).map ((MonoidalClosed.pre (q.Q.map f.unop)).app (r.R.obj Y)) ≫ 𝟙 _ =
        𝟙 _ ≫ (π).map (eHomWhiskerRight PointedCGWH.{u, v} (q.Q.map f.unop) (r.R.obj Y))
      rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight, Category.comp_id,
        Category.id_comp])

/-- The derived based mapping object is the derived self-enriched Hom. -/
def derivedHomTransport :
    derivedInternalHom q r ≅
      derived (V := PointedCGWH.{u, v}) q r selfHomClassCompatibility :=
  Localization.lift₂NatIso (π).op π (weakEquivalences PointedCGWH).op
    (weakEquivalences PointedCGWH) (rawHom q r) (ChosenEnrichedHomLocalization.raw q r)
    (derivedInternalHom q r) (derived q r selfHomClassCompatibility) (derivedHomRawIso q r)

/-- On projected objects the transport is the composite of the two coordinate isomorphisms. -/
theorem derivedHomTransport_app (X Y : PointedCGWH.{u, v}) :
    ((derivedHomTransport q r).hom.app (op ((π).obj X))).app ((π).obj Y) =
      (homComparison q r X Y).hom ≫ (valueIso q r selfHomClassCompatibility X Y).inv := by
  have := Localization.lift₂NatTrans_app_app (π).op π (weakEquivalences PointedCGWH).op
    (weakEquivalences PointedCGWH) (rawHom q r) (ChosenEnrichedHomLocalization.raw q r)
    (derivedInternalHom q r) (derived q r selfHomClassCompatibility)
    (derivedHomRawIso q r).hom (op X) Y
  refine this.trans ?_
  change (homComparison q r X Y).hom ≫ 𝟙 _ ≫ (valueIso q r selfHomClassCompatibility X Y).inv = _
  rw [Category.id_comp]

/-- Maps of the pointed homotopy category correspond to maps from `S⁰` into the derived based
mapping object, through the derived right unitor and the derived tensor–Hom adjunction. -/
def sphereZeroHomEquiv (A Z : Ho) :
    (A ⟶ Z) ≃ ((π).obj (𝟙_ PointedCGWH.{u, v}) ⟶ ((derivedInternalHom q r).obj (op A)).obj Z) :=
  (((derivedRightUnitor q).app A).symm.homCongr (Iso.refl Z)).trans
    (DerivedTensorSourceAdjunction.homEquiv q r A ((π).obj (𝟙_ PointedCGWH.{u, v})) Z)

theorem sphereZeroHomEquiv_apply (A Z : Ho) (f : A ⟶ Z) :
    sphereZeroHomEquiv q r A Z f =
      DerivedTensorSourceAdjunction.homEquiv q r A ((π).obj (𝟙_ PointedCGWH)) Z
        ((derivedRightUnitor q).hom.app A ≫ f) := by
  change DerivedTensorSourceAdjunction.homEquiv q r A _ Z
    ((derivedRightUnitor q).hom.app A ≫ f ≫ 𝟙 Z) = _
  rw [Category.comp_id]

/-- For the derived closed structure, the `S⁰`-Hom equivalence is the curry of a morphism. -/
theorem sphereZeroHomEquiv_eq_curry' (A Z : Ho) (f : A ⟶ Z) :
    letI : MonoidalCategory Ho := MonoidalHo.monoidalCategory q
    letI : MonoidalClosed Ho := MonoidalHo.monoidalClosed q r
    sphereZeroHomEquiv q r A Z f = MonoidalClosed.curry' f := by
  let _ : MonoidalCategory Ho := MonoidalHo.monoidalCategory q
  let _ : MonoidalClosed Ho := MonoidalHo.monoidalClosed q r
  rw [sphereZeroHomEquiv_apply]
  exact (MonoidalHo.curry_eq q r A _ Z _).symm

/-- The point-set content: on an original pointed map, the `S⁰`-Hom equivalence followed by the
derived Hom coordinate is the projected curry of `f` with the replacement counit and unit. -/
theorem sphereZeroHomEquiv_coordinate (X Y : PointedCGWH.{u, v}) (f : X ⟶ Y) :
    sphereZeroHomEquiv q r ((π).obj X) ((π).obj Y) ((π).map f) ≫
        (homComparison q r X Y).hom =
      (π).map (MonoidalClosed.curry' f ≫ (MonoidalClosed.pre (q.q.app X)).app Y ≫
        (ihom (q.Q.obj X)).map (r.r.app Y)) := by
  have hmap : ∀ g : q.Q.obj X ⊗ q.Q.obj (𝟙_ PointedCGWH.{u, v}) ⟶ r.R.obj Y,
      DerivedTensorSourceAdjunctionSource.originalHomEquiv q r X (𝟙_ _) Y ((π).map g) =
        (π).map (MonoidalClosed.curry g) := by
    intro g
    let _ : IsCofibrant (q.Q.obj X) := q.q_cofibrant X
    let _ : IsCofibrant (q.Q.obj (𝟙_ PointedCGWH.{u, v})) := q.q_cofibrant _
    let _ : IsFibrant (r.R.obj Y) := r.r_fibrant Y
    let _ : (ihom.adjunction (q.Q.obj X)).IsQuillenAdjunction :=
      (inferInstance : IsClosedSymmetricMonoidalModelCategory PointedCGWH.{u, v})
        |>.toMonoidalPushoutProductAxiom |>.ihomAdjunction_isQuillenAdjunction _
    exact QuillenOrdinaryHoHom.homEquiv_map (ihom.adjunction (q.Q.obj X)) _ _ g
  have hρ : (comparison q X (𝟙_ PointedCGWH.{u, v})).inv ≫
      (derivedRightUnitor q).hom.app ((π).obj X) =
        (π).map ((q.q.app X ⊗ₘ q.q.app (𝟙_ _)) ≫ (ρ_ X).hom) := by
    rw [derivedRightUnitor_hom_source, ordinaryComparison, Category.assoc, Iso.inv_hom_id_assoc,
      cofibrantComparisonMap, (π).map_comp]
  have hr : (DerivedTensorSourceAdjunctionSource.rProjectionIso r).hom.app Y =
      (π).map (r.r.app Y) := by
    simp [DerivedTensorSourceAdjunctionSource.rProjectionIso]
  have hq : (DerivedTensorSourceAdjunctionSource.qProjectionIso q).hom.app
      (𝟙_ PointedCGWH.{u, v}) = (π).map (q.q.app (𝟙_ _)) := by
    simp [DerivedTensorSourceAdjunctionSource.qProjectionIso]
  have key : MonoidalClosed.curry
      ((q.q.app X ⊗ₘ q.q.app (𝟙_ _)) ≫ (ρ_ X).hom ≫ f ≫ r.r.app Y) =
      q.q.app (𝟙_ PointedCGWH.{u, v}) ≫ MonoidalClosed.curry' f ≫
        (MonoidalClosed.pre (q.q.app X)).app Y ≫ (ihom (q.Q.obj X)).map (r.r.app Y) := by
    rw [MonoidalClosed.curry', MonoidalClosed.curry_pre_app_assoc,
      ← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left,
      tensorHom_def']
    simp only [Category.assoc]
  rw [sphereZeroHomEquiv_apply, DerivedTensorSourceAdjunction.homEquiv_source,
    DerivedTensorSourceAdjunctionSource.representedHomEquiv_apply]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc (comparison q X (𝟙_ PointedCGWH.{u, v})).inv, hρ, hr, ← (π).map_comp,
    ← (π).map_comp, Category.assoc, hmap, key, ← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom, hq,
    ← (π).map_comp]

/-- Transported to the derived self-enriched Hom, the `S⁰`-Hom equivalence of an original pointed
map is its projected point-set curry followed by the map from the original based mapping
object. -/
theorem sphereZeroHomEquiv_transport (X Y : PointedCGWH.{u, v}) (f : X ⟶ Y) :
    sphereZeroHomEquiv q r ((π).obj X) ((π).obj Y) ((π).map f) ≫
        ((derivedHomTransport q r).hom.app (op ((π).obj X))).app ((π).obj Y) =
      (π).map (MonoidalClosed.curry' f) ≫
        ((originalToDerived q r selfHomClassCompatibility).app (op X)).app Y := by
  have e : eHomWhiskerRight PointedCGWH.{u, v} (q.q.app X) ((𝟭 PointedCGWH.{u, v}).obj Y) ≫
      eHomWhiskerLeft PointedCGWH.{u, v} (q.Q.obj X) (r.r.app Y) =
        (MonoidalClosed.pre (q.q.app X)).app Y ≫ (ihom (q.Q.obj X)).map (r.r.app Y) := by
    rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight,
      MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft]
    rfl
  rw [derivedHomTransport_app, ← Category.assoc, sphereZeroHomEquiv_coordinate, (π).map_comp,
    Category.assoc]
  congr 1
  exact (congrArg (fun k ↦ (π).map k ≫ (valueIso q r selfHomClassCompatibility X Y).inv) e).symm

end PointedCGWH
