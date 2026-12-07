/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.Counit.StrongTrans

/-!
# Chosen inverse pseudofunctor and counit clients

These clients exercise heterogeneous specified-equivalence transport, the assembled chosen
inverse pseudofunctor and its biequivalence property, and the actual counit strong
transformation. They retain all six bicategorical universe levels and do not identify a chosen
object representative with its target.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.IsBiequivalence

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F : B ⥤ᵖ C}

namespace InversePseudofunctorCounitTests

/-! ## Generic specified-equivalence transport -/

theorem transport_object {E₀ X E₁ Y : C}
    (e₀ : Bicategory.SpecifiedEquivalence E₀ X)
    (e₁ : Bicategory.SpecifiedEquivalence E₁ Y) (f : X ⟶ Y) :
    (Bicategory.SpecifiedEquivalence.transportFunctor e₀ e₁).obj f =
      e₀.hom ≫ (f ≫ e₁.inv) :=
  Bicategory.SpecifiedEquivalence.transportFunctor_obj e₀ e₁ f

theorem transport_map {E₀ X E₁ Y : C}
    (e₀ : Bicategory.SpecifiedEquivalence E₀ X)
    (e₁ : Bicategory.SpecifiedEquivalence E₁ Y)
    {f g : X ⟶ Y} (eta : f ⟶ g) :
    (Bicategory.SpecifiedEquivalence.transportFunctor e₀ e₁).map eta =
      e₀.hom ◁ (eta ▷ e₁.inv) :=
  Bicategory.SpecifiedEquivalence.transportFunctor_map e₀ e₁ eta

theorem transport_compositor_hom {E₀ X E₁ Y E₂ Z : C}
    (e₀ : Bicategory.SpecifiedEquivalence E₀ X)
    (e₁ : Bicategory.SpecifiedEquivalence E₁ Y)
    (e₂ : Bicategory.SpecifiedEquivalence E₂ Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    let q := g ≫ e₂.inv
    let s₁ := whiskerLeftIso e₀.hom (α_ f g e₂.inv)
    let s₂ := whiskerLeftIso e₀.hom
      (whiskerLeftIso f ((λ_ q).symm ≪≫ whiskerRightIso e₁.counit.symm q))
    let s₃ := whiskerLeftIso e₀.hom
      (whiskerLeftIso f (α_ e₁.inv e₁.hom q) ≪≫
        (α_ f e₁.inv (e₁.hom ≫ q)).symm)
    let s₄ := (α_ e₀.hom (f ≫ e₁.inv) (e₁.hom ≫ q)).symm
    (Bicategory.SpecifiedEquivalence.transportMapCompIso e₀ e₁ e₂ f g).hom =
      s₁.hom ≫ s₂.hom ≫ s₃.hom ≫ s₄.hom :=
  Bicategory.SpecifiedEquivalence.transportMapCompIso_hom e₀ e₁ e₂ f g

theorem transport_compositor_inv {E₀ X E₁ Y E₂ Z : C}
    (e₀ : Bicategory.SpecifiedEquivalence E₀ X)
    (e₁ : Bicategory.SpecifiedEquivalence E₁ Y)
    (e₂ : Bicategory.SpecifiedEquivalence E₂ Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    let q := g ≫ e₂.inv
    let s₁ := whiskerLeftIso e₀.hom (α_ f g e₂.inv)
    let s₂ := whiskerLeftIso e₀.hom
      (whiskerLeftIso f ((λ_ q).symm ≪≫ whiskerRightIso e₁.counit.symm q))
    let s₃ := whiskerLeftIso e₀.hom
      (whiskerLeftIso f (α_ e₁.inv e₁.hom q) ≪≫
        (α_ f e₁.inv (e₁.hom ≫ q)).symm)
    let s₄ := (α_ e₀.hom (f ≫ e₁.inv) (e₁.hom ≫ q)).symm
    (Bicategory.SpecifiedEquivalence.transportMapCompIso e₀ e₁ e₂ f g).inv =
      ((s₄.inv ≫ s₃.inv) ≫ s₂.inv) ≫ s₁.inv :=
  Bicategory.SpecifiedEquivalence.transportMapCompIso_inv e₀ e₁ e₂ f g

theorem transport_counit_hom {E₀ X E₁ Y : C}
    (e₀ : Bicategory.SpecifiedEquivalence E₀ X)
    (e₁ : Bicategory.SpecifiedEquivalence E₁ Y) (f : X ⟶ Y) :
    let s₁ := α_ e₀.hom (f ≫ e₁.inv) e₁.hom
    let s₂ := whiskerLeftIso e₀.hom (α_ f e₁.inv e₁.hom)
    let s₃ := whiskerLeftIso e₀.hom (whiskerLeftIso f e₁.counit)
    let s₄ := whiskerLeftIso e₀.hom (ρ_ f)
    (Bicategory.SpecifiedEquivalence.transportCounitIso e₀ e₁ f).hom =
      s₁.hom ≫ s₂.hom ≫ s₃.hom ≫ s₄.hom :=
  Bicategory.SpecifiedEquivalence.transportCounitIso_hom e₀ e₁ f

theorem transport_counit_inv {E₀ X E₁ Y : C}
    (e₀ : Bicategory.SpecifiedEquivalence E₀ X)
    (e₁ : Bicategory.SpecifiedEquivalence E₁ Y) (f : X ⟶ Y) :
    let s₁ := α_ e₀.hom (f ≫ e₁.inv) e₁.hom
    let s₂ := whiskerLeftIso e₀.hom (α_ f e₁.inv e₁.hom)
    let s₃ := whiskerLeftIso e₀.hom (whiskerLeftIso f e₁.counit)
    let s₄ := whiskerLeftIso e₀.hom (ρ_ f)
    (Bicategory.SpecifiedEquivalence.transportCounitIso e₀ e₁ f).inv =
      ((s₄.inv ≫ s₃.inv) ≫ s₂.inv) ≫ s₁.inv :=
  Bicategory.SpecifiedEquivalence.transportCounitIso_inv e₀ e₁ f

theorem transport_counit_naturality {E₀ X E₁ Y : C}
    (e₀ : Bicategory.SpecifiedEquivalence E₀ X)
    (e₁ : Bicategory.SpecifiedEquivalence E₁ Y)
    {f g : X ⟶ Y} (eta : f ⟶ g) :
    ((Bicategory.SpecifiedEquivalence.transportFunctor e₀ e₁).map eta ▷ e₁.hom) ≫
        (Bicategory.SpecifiedEquivalence.transportCounitIso e₀ e₁ g).hom =
      (Bicategory.SpecifiedEquivalence.transportCounitIso e₀ e₁ f).hom ≫
        e₀.hom ◁ eta :=
  Bicategory.SpecifiedEquivalence.transportCounitIso_naturality e₀ e₁ eta

theorem transport_counit_composition {E₀ X E₁ Y E₂ Z : C}
    (e₀ : Bicategory.SpecifiedEquivalence E₀ X)
    (e₁ : Bicategory.SpecifiedEquivalence E₁ Y)
    (e₂ : Bicategory.SpecifiedEquivalence E₂ Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((Bicategory.SpecifiedEquivalence.transportMapCompIso e₀ e₁ e₂ f g).hom ▷
        e₂.hom) ≫
        leftAdjointSquare.vcomp
          (Bicategory.SpecifiedEquivalence.transportCounitIso e₀ e₁ f).hom
          (Bicategory.SpecifiedEquivalence.transportCounitIso e₁ e₂ g).hom =
      (Bicategory.SpecifiedEquivalence.transportCounitIso e₀ e₂ (f ≫ g)).hom :=
  Bicategory.SpecifiedEquivalence.transportCounit_comp e₀ e₁ e₂ f g

theorem transport_counit_nat_iso_app {E₀ X E₁ Y : C}
    (e₀ : Bicategory.SpecifiedEquivalence E₀ X)
    (e₁ : Bicategory.SpecifiedEquivalence E₁ Y) (f : X ⟶ Y) :
    (Bicategory.SpecifiedEquivalence.transportCounitNatIso e₀ e₁).app f =
      Bicategory.SpecifiedEquivalence.transportCounitIso e₀ e₁ f :=
  Bicategory.SpecifiedEquivalence.transportCounitNatIso_app e₀ e₁ f

/-! ## The assembled inverse pseudofunctor -/

theorem assembled_prelax (hF : F.IsBiequivalence) :
    (inversePseudofunctor hF).toPrelaxFunctor = inversePrelax hF :=
  inversePseudofunctor_toPrelaxFunctor hF

theorem assembled_object (hF : F.IsBiequivalence) (c : C) :
    (inversePseudofunctor hF).obj c = objPreimage hF c :=
  inversePseudofunctor_obj hF c

theorem assembled_hom_functor (hF : F.IsBiequivalence) (c d : C) :
    (inversePseudofunctor hF).toPrelaxFunctor.mapFunctor c d =
      inverseHomFunctor hF c d :=
  inversePseudofunctor_mapFunctor hF c d

theorem assembled_map_id (hF : F.IsBiequivalence) (c : C) :
    (inversePseudofunctor hF).mapId c = inversePrelaxMapIdIso hF c :=
  inversePseudofunctor_mapId hF c

theorem assembled_map_comp (hF : F.IsBiequivalence)
    {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    (inversePseudofunctor hF).mapComp f g = inversePrelaxMapCompIso hF f g :=
  inversePseudofunctor_mapComp hF f g

theorem assembled_left_naturality (hF : F.IsBiequivalence)
    {a b c : C} {f f' : a ⟶ b} (eta : f ⟶ f') (g : b ⟶ c) :
    (inversePseudofunctor hF).map₂ (eta ▷ g) ≫
        (inversePrelaxMapCompIso hF f' g).hom =
      (inversePrelaxMapCompIso hF f g).hom ≫
        (inversePseudofunctor hF).map₂ eta ▷ (inversePseudofunctor hF).map g :=
  (inversePseudofunctor hF).toOplax.mapComp_naturality_left eta g

theorem assembled_right_naturality (hF : F.IsBiequivalence)
    {a b c : C} (f : a ⟶ b) {g g' : b ⟶ c} (eta : g ⟶ g') :
    (inversePseudofunctor hF).map₂ (f ◁ eta) ≫
        (inversePrelaxMapCompIso hF f g').hom =
      (inversePrelaxMapCompIso hF f g).hom ≫
        (inversePseudofunctor hF).map f ◁ (inversePseudofunctor hF).map₂ eta :=
  (inversePseudofunctor hF).toOplax.mapComp_naturality_right f eta

theorem assembled_associator (hF : F.IsBiequivalence)
    {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (inversePseudofunctor hF).map₂ (α_ f g h).hom ≫
        (inversePrelaxMapCompIso hF f (g ≫ h)).hom ≫
        (inversePseudofunctor hF).map f ◁
          (inversePrelaxMapCompIso hF g h).hom =
      (inversePrelaxMapCompIso hF (f ≫ g) h).hom ≫
        (inversePrelaxMapCompIso hF f g).hom ▷ (inversePseudofunctor hF).map h ≫
        (α_ ((inversePseudofunctor hF).map f)
          ((inversePseudofunctor hF).map g) ((inversePseudofunctor hF).map h)).hom :=
  (inversePseudofunctor hF).toOplax.map₂_associator f g h

theorem assembled_left_unitor (hF : F.IsBiequivalence) {a b : C} (f : a ⟶ b) :
    (inversePseudofunctor hF).map₂ (λ_ f).hom =
      (inversePrelaxMapCompIso hF (𝟙 a) f).hom ≫
        (inversePrelaxMapIdIso hF a).hom ▷ (inversePseudofunctor hF).map f ≫
        (λ_ ((inversePseudofunctor hF).map f)).hom :=
  (inversePseudofunctor hF).map₂_left_unitor f

theorem assembled_right_unitor (hF : F.IsBiequivalence) {a b : C} (f : a ⟶ b) :
    (inversePseudofunctor hF).map₂ (ρ_ f).hom =
      (inversePrelaxMapCompIso hF f (𝟙 b)).hom ≫
        (inversePseudofunctor hF).map f ◁ (inversePrelaxMapIdIso hF b).hom ≫
        (ρ_ ((inversePseudofunctor hF).map f)).hom :=
  (inversePseudofunctor hF).map₂_right_unitor f

/-! ## Biequivalence clients -/

theorem inverse_local_equivalence (hF : F.IsBiequivalence) (c d : C) :
    ((inversePseudofunctor hF).toPrelaxFunctor.mapFunctor c d).IsEquivalence :=
  (inversePseudofunctor_isBiequivalence hF).localEquivalence c d

theorem inverse_object_surjectivity (hF : F.IsBiequivalence) (b : B) :
    ∃ c : C, Bicategory.IsEquivalent ((inversePseudofunctor hF).obj c) b :=
  (inversePseudofunctor_isBiequivalence hF).biessSurj b

theorem inverse_biequivalence_exists (hF : F.IsBiequivalence) :
    ∃ G : C ⥤ᵖ B, G.IsBiequivalence :=
  exists_inverse_isBiequivalence hF

/-! ## The actual counit strong transformation -/

theorem counit_composite_map_id (hF : F.IsBiequivalence) (c : C) :
    ((inversePseudofunctor hF).comp F).mapId c =
      inverseCounitCompositeMapIdIso hF c :=
  inverseCounitCompositeMapIdIso_eq hF c

theorem counit_composite_map_comp (hF : F.IsBiequivalence)
    {c d k : C} (f : c ⟶ d) (g : d ⟶ k) :
    ((inversePseudofunctor hF).comp F).mapComp f g =
      inverseCounitSourceMapCompIso hF f g :=
  inverseCounitSourceMapCompIso_eq hF f g

theorem counit_app (hF : F.IsBiequivalence) (c : C) :
    (inverseCounitStrongTrans hF).app c =
      (objObjPreimageEquivalence hF c).hom :=
  inverseCounitStrongTrans_app hF c

theorem counit_naturality_iso (hF : F.IsBiequivalence)
    {c d : C} (f : c ⟶ d) :
    (inverseCounitStrongTrans hF).naturality f =
      inverseCounitNaturalityIso hF f :=
  inverseCounitStrongTrans_naturality hF f

theorem counit_arbitrary_two_cell (hF : F.IsBiequivalence)
    {c d : C} {f g : c ⟶ d} (eta : f ⟶ g) :
    (((inversePseudofunctor hF).comp F).map₂ eta ▷
        (inverseCounitStrongTrans hF).app d) ≫
        ((inverseCounitStrongTrans hF).naturality g).hom =
      ((inverseCounitStrongTrans hF).naturality f).hom ≫
        (inverseCounitStrongTrans hF).app c ◁ (Pseudofunctor.id C).map₂ eta :=
  (inverseCounitStrongTrans hF).naturality_naturality eta

theorem counit_identity_field (hF : F.IsBiequivalence) (c : C) :
    let P := (inversePseudofunctor hF).comp F
    let Q := Pseudofunctor.id C
    let epsilon := inverseCounitStrongTrans hF
    (epsilon.naturality (𝟙 c)).hom ≫ epsilon.app c ◁ (Q.mapId c).hom =
      (P.mapId c).hom ▷ epsilon.app c ≫
        (λ_ (epsilon.app c)).hom ≫ (ρ_ (epsilon.app c)).inv :=
  (inverseCounitStrongTrans hF).naturality_id c

theorem counit_composition_field (hF : F.IsBiequivalence)
    {c d k : C} (f : c ⟶ d) (g : d ⟶ k) :
    let P := (inversePseudofunctor hF).comp F
    let Q := Pseudofunctor.id C
    let epsilon := inverseCounitStrongTrans hF
    (epsilon.naturality (f ≫ g)).hom ≫
        epsilon.app c ◁ (Q.mapComp f g).hom =
      (P.mapComp f g).hom ▷ epsilon.app k ≫
        (α_ (P.map f) (P.map g) (epsilon.app k)).hom ≫
        P.map f ◁ (epsilon.naturality g).hom ≫
        (α_ (P.map f) (epsilon.app d) (Q.map g)).inv ≫
        (epsilon.naturality f).hom ▷ Q.map g ≫
        (α_ (epsilon.app c) (Q.map f) (Q.map g)).hom :=
  (inverseCounitStrongTrans hF).naturality_comp f g

end InversePseudofunctorCounitTests

end CategoryTheory.Pseudofunctor.IsBiequivalence
